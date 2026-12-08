import Mathlib
import ThreePrime649529C5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime36637 : Nat.Prime 36637 := by
  apply prime_of_checked 36637 5 [2,2,3,43,71] (by decide +kernel)
  · exact @power_one 36637 5 (36637-1) [false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 36637)^((36637-1)/2) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/2) [false,true,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 36637)^((36637-1)/3) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/3) [false,false,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 36637)^((36637-1)/43) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/43) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 36637)^((36637-1)/71) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/71) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime43,h43,prime71,h71,True.intro⟩

theorem prime37199 : Nat.Prime 37199 := by
  apply prime_of_checked 37199 7 [2,7,2657] (by decide +kernel)
  · exact @power_one 37199 7 (37199-1) [false,true,true,true,false,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 37199)^((37199-1)/2) ≠ 1 :=
      @power_ne_one 37199 7 ((37199-1)/2) [true,true,true,false,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 37199)^((37199-1)/7) ≠ 1 :=
      @power_ne_one 37199 7 ((37199-1)/7) [false,true,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2657 : (7 : ZMod 37199)^((37199-1)/2657) ≠ 1 :=
      @power_ne_one 37199 7 ((37199-1)/2657) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime2657,h2657,True.intro⟩

theorem prime39023 : Nat.Prime 39023 := by
  apply prime_of_checked 39023 5 [2,109,179] (by decide +kernel)
  · exact @power_one 39023 5 (39023-1) [false,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 39023)^((39023-1)/2) ≠ 1 :=
      @power_ne_one 39023 5 ((39023-1)/2) [true,true,true,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (5 : ZMod 39023)^((39023-1)/109) ≠ 1 :=
      @power_ne_one 39023 5 ((39023-1)/109) [false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (5 : ZMod 39023)^((39023-1)/179) ≠ 1 :=
      @power_ne_one 39023 5 ((39023-1)/179) [false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime109,h109,prime179,h179,True.intro⟩

theorem prime39181 : Nat.Prime 39181 := by
  apply prime_of_checked 39181 6 [2,2,3,5,653] (by decide +kernel)
  · exact @power_one 39181 6 (39181-1) [false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 39181)^((39181-1)/2) ≠ 1 :=
      @power_ne_one 39181 6 ((39181-1)/2) [false,true,true,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 39181)^((39181-1)/3) ≠ 1 :=
      @power_ne_one 39181 6 ((39181-1)/3) [false,false,true,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 39181)^((39181-1)/5) ≠ 1 :=
      @power_ne_one 39181 6 ((39181-1)/5) [false,false,true,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h653 : (6 : ZMod 39181)^((39181-1)/653) ≠ 1 :=
      @power_ne_one 39181 6 ((39181-1)/653) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime653,h653,True.intro⟩

theorem prime39241 : Nat.Prime 39241 := by
  apply prime_of_checked 39241 7 [2,2,2,3,3,5,109] (by decide +kernel)
  · exact @power_one 39241 7 (39241-1) [false,false,false,true,false,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 39241)^((39241-1)/2) ≠ 1 :=
      @power_ne_one 39241 7 ((39241-1)/2) [false,false,true,false,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 39241)^((39241-1)/3) ≠ 1 :=
      @power_ne_one 39241 7 ((39241-1)/3) [false,false,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 39241)^((39241-1)/5) ≠ 1 :=
      @power_ne_one 39241 7 ((39241-1)/5) [false,false,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (7 : ZMod 39241)^((39241-1)/109) ≠ 1 :=
      @power_ne_one 39241 7 ((39241-1)/109) [false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime109,h109,True.intro⟩

theorem prime40009 : Nat.Prime 40009 := by
  apply prime_of_checked 40009 11 [2,2,2,3,1667] (by decide +kernel)
  · exact @power_one 40009 11 (40009-1) [false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 40009)^((40009-1)/2) ≠ 1 :=
      @power_ne_one 40009 11 ((40009-1)/2) [false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 40009)^((40009-1)/3) ≠ 1 :=
      @power_ne_one 40009 11 ((40009-1)/3) [false,false,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1667 : (11 : ZMod 40009)^((40009-1)/1667) ≠ 1 :=
      @power_ne_one 40009 11 ((40009-1)/1667) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime1667,h1667,True.intro⟩

theorem prime43613 : Nat.Prime 43613 := by
  apply prime_of_checked 43613 2 [2,2,10903] (by decide +kernel)
  · exact @power_one 43613 2 (43613-1) [false,false,true,true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 43613)^((43613-1)/2) ≠ 1 :=
      @power_ne_one 43613 2 ((43613-1)/2) [false,true,true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10903 : (2 : ZMod 43613)^((43613-1)/10903) ≠ 1 :=
      @power_ne_one 43613 2 ((43613-1)/10903) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime10903,h10903,True.intro⟩

theorem prime43963 : Nat.Prime 43963 := by
  apply prime_of_checked 43963 12 [2,3,17,431] (by decide +kernel)
  · exact @power_one 43963 12 (43963-1) [false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 43963)^((43963-1)/2) ≠ 1 :=
      @power_ne_one 43963 12 ((43963-1)/2) [true,false,true,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 43963)^((43963-1)/3) ≠ 1 :=
      @power_ne_one 43963 12 ((43963-1)/3) [false,true,true,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (12 : ZMod 43963)^((43963-1)/17) ≠ 1 :=
      @power_ne_one 43963 12 ((43963-1)/17) [false,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h431 : (12 : ZMod 43963)^((43963-1)/431) ≠ 1 :=
      @power_ne_one 43963 12 ((43963-1)/431) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime431,h431,True.intro⟩

theorem prime44207 : Nat.Prime 44207 := by
  apply prime_of_checked 44207 5 [2,23,31,31] (by decide +kernel)
  · exact @power_one 44207 5 (44207-1) [false,true,true,true,false,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 44207)^((44207-1)/2) ≠ 1 :=
      @power_ne_one 44207 5 ((44207-1)/2) [true,true,true,false,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 44207)^((44207-1)/23) ≠ 1 :=
      @power_ne_one 44207 5 ((44207-1)/23) [false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 44207)^((44207-1)/31) ≠ 1 :=
      @power_ne_one 44207 5 ((44207-1)/31) [false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime31,h31,prime31,h31,True.intro⟩

theorem prime46073 : Nat.Prime 46073 := by
  apply prime_of_checked 46073 5 [2,2,2,13,443] (by decide +kernel)
  · exact @power_one 46073 5 (46073-1) [false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 46073)^((46073-1)/2) ≠ 1 :=
      @power_ne_one 46073 5 ((46073-1)/2) [false,false,true,true,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 46073)^((46073-1)/13) ≠ 1 :=
      @power_ne_one 46073 5 ((46073-1)/13) [false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h443 : (5 : ZMod 46073)^((46073-1)/443) ≠ 1 :=
      @power_ne_one 46073 5 ((46073-1)/443) [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime443,h443,True.intro⟩

theorem prime48473 : Nat.Prime 48473 := by
  apply prime_of_checked 48473 3 [2,2,2,73,83] (by decide +kernel)
  · exact @power_one 48473 3 (48473-1) [false,false,false,true,true,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 48473)^((48473-1)/2) ≠ 1 :=
      @power_ne_one 48473 3 ((48473-1)/2) [false,false,true,true,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 48473)^((48473-1)/73) ≠ 1 :=
      @power_ne_one 48473 3 ((48473-1)/73) [false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 48473)^((48473-1)/83) ≠ 1 :=
      @power_ne_one 48473 3 ((48473-1)/83) [false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime73,h73,prime83,h83,True.intro⟩

theorem prime49481 : Nat.Prime 49481 := by
  apply prime_of_checked 49481 3 [2,2,2,5,1237] (by decide +kernel)
  · exact @power_one 49481 3 (49481-1) [false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 49481)^((49481-1)/2) ≠ 1 :=
      @power_ne_one 49481 3 ((49481-1)/2) [false,false,true,false,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 49481)^((49481-1)/5) ≠ 1 :=
      @power_ne_one 49481 3 ((49481-1)/5) [false,false,false,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1237 : (3 : ZMod 49481)^((49481-1)/1237) ≠ 1 :=
      @power_ne_one 49481 3 ((49481-1)/1237) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime1237,h1237,True.intro⟩

theorem prime50707 : Nat.Prime 50707 := by
  apply prime_of_checked 50707 3 [2,3,3,3,3,313] (by decide +kernel)
  · exact @power_one 50707 3 (50707-1) [false,true,false,false,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 50707)^((50707-1)/2) ≠ 1 :=
      @power_ne_one 50707 3 ((50707-1)/2) [true,false,false,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 50707)^((50707-1)/3) ≠ 1 :=
      @power_ne_one 50707 3 ((50707-1)/3) [false,true,true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (3 : ZMod 50707)^((50707-1)/313) ≠ 1 :=
      @power_ne_one 50707 3 ((50707-1)/313) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime313,h313,True.intro⟩

theorem prime50753 : Nat.Prime 50753 := by
  apply prime_of_checked 50753 3 [2,2,2,2,2,2,13,61] (by decide +kernel)
  · exact @power_one 50753 3 (50753-1) [false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 50753)^((50753-1)/2) ≠ 1 :=
      @power_ne_one 50753 3 ((50753-1)/2) [false,false,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 50753)^((50753-1)/13) ≠ 1 :=
      @power_ne_one 50753 3 ((50753-1)/13) [false,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 50753)^((50753-1)/61) ≠ 1 :=
      @power_ne_one 50753 3 ((50753-1)/61) [false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime61,h61,True.intro⟩

theorem prime55021 : Nat.Prime 55021 := by
  apply prime_of_checked 55021 6 [2,2,3,5,7,131] (by decide +kernel)
  · exact @power_one 55021 6 (55021-1) [false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 55021)^((55021-1)/2) ≠ 1 :=
      @power_ne_one 55021 6 ((55021-1)/2) [false,true,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 55021)^((55021-1)/3) ≠ 1 :=
      @power_ne_one 55021 6 ((55021-1)/3) [false,false,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 55021)^((55021-1)/5) ≠ 1 :=
      @power_ne_one 55021 6 ((55021-1)/5) [false,false,true,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 55021)^((55021-1)/7) ≠ 1 :=
      @power_ne_one 55021 6 ((55021-1)/7) [false,false,true,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (6 : ZMod 55021)^((55021-1)/131) ≠ 1 :=
      @power_ne_one 55021 6 ((55021-1)/131) [false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime131,h131,True.intro⟩

theorem prime55837 : Nat.Prime 55837 := by
  apply prime_of_checked 55837 5 [2,2,3,3,3,11,47] (by decide +kernel)
  · exact @power_one 55837 5 (55837-1) [false,false,true,true,true,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 55837)^((55837-1)/2) ≠ 1 :=
      @power_ne_one 55837 5 ((55837-1)/2) [false,true,true,true,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 55837)^((55837-1)/3) ≠ 1 :=
      @power_ne_one 55837 5 ((55837-1)/3) [false,false,true,false,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 55837)^((55837-1)/11) ≠ 1 :=
      @power_ne_one 55837 5 ((55837-1)/11) [false,false,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 55837)^((55837-1)/47) ≠ 1 :=
      @power_ne_one 55837 5 ((55837-1)/47) [false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime11,h11,prime47,h47,True.intro⟩

theorem prime56053 : Nat.Prime 56053 := by
  apply prime_of_checked 56053 2 [2,2,3,3,3,3,173] (by decide +kernel)
  · exact @power_one 56053 2 (56053-1) [false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 56053)^((56053-1)/2) ≠ 1 :=
      @power_ne_one 56053 2 ((56053-1)/2) [false,true,false,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 56053)^((56053-1)/3) ≠ 1 :=
      @power_ne_one 56053 2 ((56053-1)/3) [false,false,true,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 56053)^((56053-1)/173) ≠ 1 :=
      @power_ne_one 56053 2 ((56053-1)/173) [false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime173,h173,True.intro⟩

theorem prime57487 : Nat.Prime 57487 := by
  apply prime_of_checked 57487 6 [2,3,11,13,67] (by decide +kernel)
  · exact @power_one 57487 6 (57487-1) [false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 57487)^((57487-1)/2) ≠ 1 :=
      @power_ne_one 57487 6 ((57487-1)/2) [true,true,true,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 57487)^((57487-1)/3) ≠ 1 :=
      @power_ne_one 57487 6 ((57487-1)/3) [false,true,false,true,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 57487)^((57487-1)/11) ≠ 1 :=
      @power_ne_one 57487 6 ((57487-1)/11) [false,true,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 57487)^((57487-1)/13) ≠ 1 :=
      @power_ne_one 57487 6 ((57487-1)/13) [false,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (6 : ZMod 57487)^((57487-1)/67) ≠ 1 :=
      @power_ne_one 57487 6 ((57487-1)/67) [false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime13,h13,prime67,h67,True.intro⟩

theorem prime58889 : Nat.Prime 58889 := by
  apply prime_of_checked 58889 3 [2,2,2,17,433] (by decide +kernel)
  · exact @power_one 58889 3 (58889-1) [false,false,false,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 58889)^((58889-1)/2) ≠ 1 :=
      @power_ne_one 58889 3 ((58889-1)/2) [false,false,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 58889)^((58889-1)/17) ≠ 1 :=
      @power_ne_one 58889 3 ((58889-1)/17) [false,false,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h433 : (3 : ZMod 58889)^((58889-1)/433) ≠ 1 :=
      @power_ne_one 58889 3 ((58889-1)/433) [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime433,h433,True.intro⟩

theorem prime59359 : Nat.Prime 59359 := by
  apply prime_of_checked 59359 6 [2,3,13,761] (by decide +kernel)
  · exact @power_one 59359 6 (59359-1) [false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 59359)^((59359-1)/2) ≠ 1 :=
      @power_ne_one 59359 6 ((59359-1)/2) [true,true,true,true,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 59359)^((59359-1)/3) ≠ 1 :=
      @power_ne_one 59359 6 ((59359-1)/3) [false,true,false,true,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 59359)^((59359-1)/13) ≠ 1 :=
      @power_ne_one 59359 6 ((59359-1)/13) [false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (6 : ZMod 59359)^((59359-1)/761) ≠ 1 :=
      @power_ne_one 59359 6 ((59359-1)/761) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime761,h761,True.intro⟩

theorem prime59509 : Nat.Prime 59509 := by
  apply prime_of_checked 59509 10 [2,2,3,3,3,19,29] (by decide +kernel)
  · exact @power_one 59509 10 (59509-1) [false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 59509)^((59509-1)/2) ≠ 1 :=
      @power_ne_one 59509 10 ((59509-1)/2) [false,true,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 59509)^((59509-1)/3) ≠ 1 :=
      @power_ne_one 59509 10 ((59509-1)/3) [false,false,true,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (10 : ZMod 59509)^((59509-1)/19) ≠ 1 :=
      @power_ne_one 59509 10 ((59509-1)/19) [false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (10 : ZMod 59509)^((59509-1)/29) ≠ 1 :=
      @power_ne_one 59509 10 ((59509-1)/29) [false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime19,h19,prime29,h29,True.intro⟩

theorem prime64187 : Nat.Prime 64187 := by
  apply prime_of_checked 64187 2 [2,67,479] (by decide +kernel)
  · exact @power_one 64187 2 (64187-1) [false,true,false,true,true,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 64187)^((64187-1)/2) ≠ 1 :=
      @power_ne_one 64187 2 ((64187-1)/2) [true,false,true,true,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 64187)^((64187-1)/67) ≠ 1 :=
      @power_ne_one 64187 2 ((64187-1)/67) [false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h479 : (2 : ZMod 64187)^((64187-1)/479) ≠ 1 :=
      @power_ne_one 64187 2 ((64187-1)/479) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime67,h67,prime479,h479,True.intro⟩

theorem prime66791 : Nat.Prime 66791 := by
  apply prime_of_checked 66791 7 [2,5,6679] (by decide +kernel)
  · exact @power_one 66791 7 (66791-1) [false,true,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 66791)^((66791-1)/2) ≠ 1 :=
      @power_ne_one 66791 7 ((66791-1)/2) [true,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 66791)^((66791-1)/5) ≠ 1 :=
      @power_ne_one 66791 7 ((66791-1)/5) [false,true,true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6679 : (7 : ZMod 66791)^((66791-1)/6679) ≠ 1 :=
      @power_ne_one 66791 7 ((66791-1)/6679) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime6679,h6679,True.intro⟩

theorem prime67853 : Nat.Prime 67853 := by
  apply prime_of_checked 67853 2 [2,2,16963] (by decide +kernel)
  · exact @power_one 67853 2 (67853-1) [false,false,true,true,false,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 67853)^((67853-1)/2) ≠ 1 :=
      @power_ne_one 67853 2 ((67853-1)/2) [false,true,true,false,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16963 : (2 : ZMod 67853)^((67853-1)/16963) ≠ 1 :=
      @power_ne_one 67853 2 ((67853-1)/16963) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime16963,h16963,True.intro⟩

theorem prime73651 : Nat.Prime 73651 := by
  apply prime_of_checked 73651 2 [2,3,5,5,491] (by decide +kernel)
  · exact @power_one 73651 2 (73651-1) [false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 73651)^((73651-1)/2) ≠ 1 :=
      @power_ne_one 73651 2 ((73651-1)/2) [true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 73651)^((73651-1)/3) ≠ 1 :=
      @power_ne_one 73651 2 ((73651-1)/3) [false,true,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 73651)^((73651-1)/5) ≠ 1 :=
      @power_ne_one 73651 2 ((73651-1)/5) [false,true,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h491 : (2 : ZMod 73651)^((73651-1)/491) ≠ 1 :=
      @power_ne_one 73651 2 ((73651-1)/491) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime491,h491,True.intro⟩

theorem prime75391 : Nat.Prime 75391 := by
  apply prime_of_checked 75391 3 [2,3,5,7,359] (by decide +kernel)
  · exact @power_one 75391 3 (75391-1) [false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 75391)^((75391-1)/2) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/2) [true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 75391)^((75391-1)/3) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/3) [false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 75391)^((75391-1)/5) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/5) [false,true,true,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 75391)^((75391-1)/7) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/7) [false,true,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h359 : (3 : ZMod 75391)^((75391-1)/359) ≠ 1 :=
      @power_ne_one 75391 3 ((75391-1)/359) [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime359,h359,True.intro⟩

theorem prime80527 : Nat.Prime 80527 := by
  apply prime_of_checked 80527 3 [2,3,13421] (by decide +kernel)
  · exact @power_one 80527 3 (80527-1) [false,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 80527)^((80527-1)/2) ≠ 1 :=
      @power_ne_one 80527 3 ((80527-1)/2) [true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 80527)^((80527-1)/3) ≠ 1 :=
      @power_ne_one 80527 3 ((80527-1)/3) [false,true,false,true,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13421 : (3 : ZMod 80527)^((80527-1)/13421) ≠ 1 :=
      @power_ne_one 80527 3 ((80527-1)/13421) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13421,h13421,True.intro⟩

theorem prime82067 : Nat.Prime 82067 := by
  apply prime_of_checked 82067 2 [2,37,1109] (by decide +kernel)
  · exact @power_one 82067 2 (82067-1) [false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 82067)^((82067-1)/2) ≠ 1 :=
      @power_ne_one 82067 2 ((82067-1)/2) [true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 82067)^((82067-1)/37) ≠ 1 :=
      @power_ne_one 82067 2 ((82067-1)/37) [false,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1109 : (2 : ZMod 82067)^((82067-1)/1109) ≠ 1 :=
      @power_ne_one 82067 2 ((82067-1)/1109) [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime37,h37,prime1109,h1109,True.intro⟩

theorem prime87623 : Nat.Prime 87623 := by
  apply prime_of_checked 87623 5 [2,193,227] (by decide +kernel)
  · exact @power_one 87623 5 (87623-1) [false,true,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 87623)^((87623-1)/2) ≠ 1 :=
      @power_ne_one 87623 5 ((87623-1)/2) [true,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h193 : (5 : ZMod 87623)^((87623-1)/193) ≠ 1 :=
      @power_ne_one 87623 5 ((87623-1)/193) [false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (5 : ZMod 87623)^((87623-1)/227) ≠ 1 :=
      @power_ne_one 87623 5 ((87623-1)/227) [false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime193,h193,prime227,h227,True.intro⟩

theorem prime93701 : Nat.Prime 93701 := by
  apply prime_of_checked 93701 2 [2,2,5,5,937] (by decide +kernel)
  · exact @power_one 93701 2 (93701-1) [false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 93701)^((93701-1)/2) ≠ 1 :=
      @power_ne_one 93701 2 ((93701-1)/2) [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 93701)^((93701-1)/5) ≠ 1 :=
      @power_ne_one 93701 2 ((93701-1)/5) [false,false,true,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h937 : (2 : ZMod 93701)^((93701-1)/937) ≠ 1 :=
      @power_ne_one 93701 2 ((93701-1)/937) [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime937,h937,True.intro⟩

theorem prime95731 : Nat.Prime 95731 := by
  apply prime_of_checked 95731 2 [2,3,5,3191] (by decide +kernel)
  · exact @power_one 95731 2 (95731-1) [false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 95731)^((95731-1)/2) ≠ 1 :=
      @power_ne_one 95731 2 ((95731-1)/2) [true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 95731)^((95731-1)/3) ≠ 1 :=
      @power_ne_one 95731 2 ((95731-1)/3) [false,true,true,false,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 95731)^((95731-1)/5) ≠ 1 :=
      @power_ne_one 95731 2 ((95731-1)/5) [false,true,false,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3191 : (2 : ZMod 95731)^((95731-1)/3191) ≠ 1 :=
      @power_ne_one 95731 2 ((95731-1)/3191) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime3191,h3191,True.intro⟩

theorem prime96737 : Nat.Prime 96737 := by
  apply prime_of_checked 96737 3 [2,2,2,2,2,3023] (by decide +kernel)
  · exact @power_one 96737 3 (96737-1) [false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 96737)^((96737-1)/2) ≠ 1 :=
      @power_ne_one 96737 3 ((96737-1)/2) [false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3023 : (3 : ZMod 96737)^((96737-1)/3023) ≠ 1 :=
      @power_ne_one 96737 3 ((96737-1)/3023) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3023,h3023,True.intro⟩

theorem prime99571 : Nat.Prime 99571 := by
  apply prime_of_checked 99571 2 [2,3,5,3319] (by decide +kernel)
  · exact @power_one 99571 2 (99571-1) [false,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99571)^((99571-1)/2) ≠ 1 :=
      @power_ne_one 99571 2 ((99571-1)/2) [true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 99571)^((99571-1)/3) ≠ 1 :=
      @power_ne_one 99571 2 ((99571-1)/3) [false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 99571)^((99571-1)/5) ≠ 1 :=
      @power_ne_one 99571 2 ((99571-1)/5) [false,true,false,true,false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3319 : (2 : ZMod 99571)^((99571-1)/3319) ≠ 1 :=
      @power_ne_one 99571 2 ((99571-1)/3319) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime3319,h3319,True.intro⟩

theorem prime104851 : Nat.Prime 104851 := by
  apply prime_of_checked 104851 13 [2,3,3,5,5,233] (by decide +kernel)
  · exact @power_one 104851 13 (104851-1) [false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 104851)^((104851-1)/2) ≠ 1 :=
      @power_ne_one 104851 13 ((104851-1)/2) [true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 104851)^((104851-1)/3) ≠ 1 :=
      @power_ne_one 104851 13 ((104851-1)/3) [false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 104851)^((104851-1)/5) ≠ 1 :=
      @power_ne_one 104851 13 ((104851-1)/5) [false,true,false,true,false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (13 : ZMod 104851)^((104851-1)/233) ≠ 1 :=
      @power_ne_one 104851 13 ((104851-1)/233) [false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime233,h233,True.intro⟩

theorem prime104879 : Nat.Prime 104879 := by
  apply prime_of_checked 104879 11 [2,41,1279] (by decide +kernel)
  · exact @power_one 104879 11 (104879-1) [false,true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 104879)^((104879-1)/2) ≠ 1 :=
      @power_ne_one 104879 11 ((104879-1)/2) [true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (11 : ZMod 104879)^((104879-1)/41) ≠ 1 :=
      @power_ne_one 104879 11 ((104879-1)/41) [false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1279 : (11 : ZMod 104879)^((104879-1)/1279) ≠ 1 :=
      @power_ne_one 104879 11 ((104879-1)/1279) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime41,h41,prime1279,h1279,True.intro⟩

theorem prime117779 : Nat.Prime 117779 := by
  apply prime_of_checked 117779 2 [2,58889] (by decide +kernel)
  · exact @power_one 117779 2 (117779-1) [false,true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 117779)^((117779-1)/2) ≠ 1 :=
      @power_ne_one 117779 2 ((117779-1)/2) [true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h58889 : (2 : ZMod 117779)^((117779-1)/58889) ≠ 1 :=
      @power_ne_one 117779 2 ((117779-1)/58889) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime58889,h58889,True.intro⟩

theorem prime126943 : Nat.Prime 126943 := by
  apply prime_of_checked 126943 6 [2,3,21157] (by decide +kernel)
  · exact @power_one 126943 6 (126943-1) [false,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 126943)^((126943-1)/2) ≠ 1 :=
      @power_ne_one 126943 6 ((126943-1)/2) [true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 126943)^((126943-1)/3) ≠ 1 :=
      @power_ne_one 126943 6 ((126943-1)/3) [false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21157 : (6 : ZMod 126943)^((126943-1)/21157) ≠ 1 :=
      @power_ne_one 126943 6 ((126943-1)/21157) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime21157,h21157,True.intro⟩

theorem prime131011 : Nat.Prime 131011 := by
  apply prime_of_checked 131011 2 [2,3,5,11,397] (by decide +kernel)
  · exact @power_one 131011 2 (131011-1) [false,true,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 131011)^((131011-1)/2) ≠ 1 :=
      @power_ne_one 131011 2 ((131011-1)/2) [true,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 131011)^((131011-1)/3) ≠ 1 :=
      @power_ne_one 131011 2 ((131011-1)/3) [false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 131011)^((131011-1)/5) ≠ 1 :=
      @power_ne_one 131011 2 ((131011-1)/5) [false,true,false,true,true,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 131011)^((131011-1)/11) ≠ 1 :=
      @power_ne_one 131011 2 ((131011-1)/11) [false,true,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h397 : (2 : ZMod 131011)^((131011-1)/397) ≠ 1 :=
      @power_ne_one 131011 2 ((131011-1)/397) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime397,h397,True.intro⟩

theorem prime133583 : Nat.Prime 133583 := by
  apply prime_of_checked 133583 5 [2,66791] (by decide +kernel)
  · exact @power_one 133583 5 (133583-1) [false,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 133583)^((133583-1)/2) ≠ 1 :=
      @power_ne_one 133583 5 ((133583-1)/2) [true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h66791 : (5 : ZMod 133583)^((133583-1)/66791) ≠ 1 :=
      @power_ne_one 133583 5 ((133583-1)/66791) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime66791,h66791,True.intro⟩

theorem prime134177 : Nat.Prime 134177 := by
  apply prime_of_checked 134177 3 [2,2,2,2,2,7,599] (by decide +kernel)
  · exact @power_one 134177 3 (134177-1) [false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 134177)^((134177-1)/2) ≠ 1 :=
      @power_ne_one 134177 3 ((134177-1)/2) [false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 134177)^((134177-1)/7) ≠ 1 :=
      @power_ne_one 134177 3 ((134177-1)/7) [false,false,false,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h599 : (3 : ZMod 134177)^((134177-1)/599) ≠ 1 :=
      @power_ne_one 134177 3 ((134177-1)/599) [false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime599,h599,True.intro⟩

end A154258.ThreePrime649529
