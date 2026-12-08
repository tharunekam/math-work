import KernelPratt
import FourthPratt001
import FourthPratt008
import FourthPratt013
import FourthPratt005
import FourthPratt003
import FourthPratt002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_244295827 : Nat.Prime 244295827 := by
  apply prime_of_checked 244295827 2 [2,3,29,229,6131] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 244295827)^((244295827-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 244295827)^((244295827-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 244295827)^((244295827-1)/29)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 244295827)^((244295827-1)/229)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6131 : (2 : ZMod 244295827)^((244295827-1)/6131)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29,h29,prime_229,h229,prime_6131,h6131,True.intro⟩

theorem prime_187130603483 : Nat.Prime 187130603483 := by
  apply prime_of_checked 187130603483 2 [2,383,244295827] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 187130603483)^((187130603483-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h383 : (2 : ZMod 187130603483)^((187130603483-1)/383)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h244295827 : (2 : ZMod 187130603483)^((187130603483-1)/244295827)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_383,h383,prime_244295827,h244295827,True.intro⟩

theorem prime_2619828448763 : Nat.Prime 2619828448763 := by
  apply prime_of_checked 2619828448763 2 [2,7,187130603483] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2619828448763)^((2619828448763-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2619828448763)^((2619828448763-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h187130603483 : (2 : ZMod 2619828448763)^((2619828448763-1)/187130603483)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_187130603483,h187130603483,True.intro⟩

theorem prime_1831 : Nat.Prime 1831 := by
  decide +kernel

theorem prime_18311 : Nat.Prime 18311 := by
  apply prime_of_checked 18311 13 [2,5,1831] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 18311)^((18311-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 18311)^((18311-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1831 : (13 : ZMod 18311)^((18311-1)/1831)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_1831,h1831,True.intro⟩

theorem prime_549331 : Nat.Prime 549331 := by
  apply prime_of_checked 549331 10 [2,3,5,18311] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 549331)^((549331-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 549331)^((549331-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 549331)^((549331-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18311 : (10 : ZMod 549331)^((549331-1)/18311)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_18311,h18311,True.intro⟩

theorem prime_82399651 : Nat.Prime 82399651 := by
  apply prime_of_checked 82399651 10 [2,3,5,5,549331] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 82399651)^((82399651-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 82399651)^((82399651-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 82399651)^((82399651-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h549331 : (10 : ZMod 82399651)^((82399651-1)/549331)≠1 := power_ne_one [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_549331,h549331,True.intro⟩

theorem prime_5932774873 : Nat.Prime 5932774873 := by
  apply prime_of_checked 5932774873 10 [2,2,2,3,3,82399651] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 5932774873)^((5932774873-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 5932774873)^((5932774873-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h82399651 : (10 : ZMod 5932774873)^((5932774873-1)/82399651)≠1 := power_ne_one [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_82399651,h82399651,True.intro⟩

theorem prime_2408706598439 : Nat.Prime 2408706598439 := by
  apply prime_of_checked 2408706598439 11 [2,7,29,5932774873] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2408706598439)^((2408706598439-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 2408706598439)^((2408706598439-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 2408706598439)^((2408706598439-1)/29)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5932774873 : (11 : ZMod 2408706598439)^((2408706598439-1)/5932774873)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_29,h29,prime_5932774873,h5932774873,True.intro⟩

theorem prime_1163 : Nat.Prime 1163 := by
  decide +kernel

theorem prime_3541 : Nat.Prime 3541 := by
  decide +kernel

theorem prime_420054667 : Nat.Prime 420054667 := by
  apply prime_of_checked 420054667 13 [2,3,17,1163,3541] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 420054667)^((420054667-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 420054667)^((420054667-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 420054667)^((420054667-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1163 : (13 : ZMod 420054667)^((420054667-1)/1163)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3541 : (13 : ZMod 420054667)^((420054667-1)/3541)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_1163,h1163,prime_3541,h3541,True.intro⟩

theorem prime_2408593460579 : Nat.Prime 2408593460579 := by
  apply prime_of_checked 2408593460579 2 [2,47,61,420054667] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,true,false,true,false,true,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2408593460579)^((2408593460579-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,true,false,true,false,true,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2408593460579)^((2408593460579-1)/47)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 2408593460579)^((2408593460579-1)/61)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h420054667 : (2 : ZMod 2408593460579)^((2408593460579-1)/420054667)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_47,h47,prime_61,h61,prime_420054667,h420054667,True.intro⟩

theorem prime_3433 : Nat.Prime 3433 := by
  decide +kernel

theorem prime_12241 : Nat.Prime 12241 := by
  apply prime_of_checked 12241 7 [2,2,2,2,3,3,5,17] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 12241)^((12241-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 12241)^((12241-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 12241)^((12241-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 12241)^((12241-1)/17)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_17,h17,True.intro⟩

theorem prime_146893 : Nat.Prime 146893 := by
  apply prime_of_checked 146893 2 [2,2,3,12241] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 146893)^((146893-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 146893)^((146893-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12241 : (2 : ZMod 146893)^((146893-1)/12241)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_12241,h12241,True.intro⟩

theorem prime_5042836691 : Nat.Prime 5042836691 := by
  apply prime_of_checked 5042836691 2 [2,5,3433,146893] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 5042836691)^((5042836691-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5042836691)^((5042836691-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3433 : (2 : ZMod 5042836691)^((5042836691-1)/3433)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h146893 : (2 : ZMod 5042836691)^((5042836691-1)/146893)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_3433,h3433,prime_146893,h146893,True.intro⟩

theorem prime_2370133244771 : Nat.Prime 2370133244771 := by
  apply prime_of_checked 2370133244771 2 [2,5,47,5042836691] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2370133244771)^((2370133244771-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2370133244771)^((2370133244771-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2370133244771)^((2370133244771-1)/47)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5042836691 : (2 : ZMod 2370133244771)^((2370133244771-1)/5042836691)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_47,h47,prime_5042836691,h5042836691,True.intro⟩

theorem prime_509 : Nat.Prime 509 := by
  decide +kernel

theorem prime_9173 : Nat.Prime 9173 := by
  decide +kernel

theorem prime_323843593 : Nat.Prime 323843593 := by
  apply prime_of_checked 323843593 5 [2,2,2,3,1471,9173] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 323843593)^((323843593-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 323843593)^((323843593-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1471 : (5 : ZMod 323843593)^((323843593-1)/1471)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9173 : (5 : ZMod 323843593)^((323843593-1)/9173)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1471,h1471,prime_9173,h9173,True.intro⟩

theorem prime_2307709443719 : Nat.Prime 2307709443719 := by
  apply prime_of_checked 2307709443719 21 [2,7,509,323843593] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (21 : ZMod 2307709443719)^((2307709443719-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (21 : ZMod 2307709443719)^((2307709443719-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h509 : (21 : ZMod 2307709443719)^((2307709443719-1)/509)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h323843593 : (21 : ZMod 2307709443719)^((2307709443719-1)/323843593)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_509,h509,prime_323843593,h323843593,True.intro⟩

theorem prime_2017 : Nat.Prime 2017 := by
  decide +kernel

theorem prime_3457 : Nat.Prime 3457 := by
  decide +kernel

theorem prime_1362059 : Nat.Prime 1362059 := by
  apply prime_of_checked 1362059 2 [2,197,3457] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1362059)^((1362059-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (2 : ZMod 1362059)^((1362059-1)/197)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3457 : (2 : ZMod 1362059)^((1362059-1)/3457)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_197,h197,prime_3457,h3457,True.intro⟩

theorem prime_19068827 : Nat.Prime 19068827 := by
  apply prime_of_checked 19068827 2 [2,7,1362059] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 19068827)^((19068827-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 19068827)^((19068827-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1362059 : (2 : ZMod 19068827)^((19068827-1)/1362059)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_1362059,h1362059,True.intro⟩

theorem prime_2307709443541 : Nat.Prime 2307709443541 := by
  apply prime_of_checked 2307709443541 2 [2,2,3,5,2017,19068827] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2307709443541)^((2307709443541-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2307709443541)^((2307709443541-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2307709443541)^((2307709443541-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2017 : (2 : ZMod 2307709443541)^((2307709443541-1)/2017)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19068827 : (2 : ZMod 2307709443541)^((2307709443541-1)/19068827)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_2017,h2017,prime_19068827,h19068827,True.intro⟩

theorem prime_7673 : Nat.Prime 7673 := by
  decide +kernel

theorem prime_120473 : Nat.Prime 120473 := by
  apply prime_of_checked 120473 3 [2,2,2,11,37,37] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 120473)^((120473-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 120473)^((120473-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 120473)^((120473-1)/37)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_37,h37,prime_37,h37,True.intro⟩

theorem prime_12529193 : Nat.Prime 12529193 := by
  apply prime_of_checked 12529193 3 [2,2,2,13,120473] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 12529193)^((12529193-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 12529193)^((12529193-1)/13)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h120473 : (3 : ZMod 12529193)^((12529193-1)/120473)≠1 := power_ne_one [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_120473,h120473,True.intro⟩

theorem prime_2307275949337 : Nat.Prime 2307275949337 := by
  apply prime_of_checked 2307275949337 5 [2,2,2,3,7673,12529193] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2307275949337)^((2307275949337-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2307275949337)^((2307275949337-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7673 : (5 : ZMod 2307275949337)^((2307275949337-1)/7673)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12529193 : (5 : ZMod 2307275949337)^((2307275949337-1)/12529193)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7673,h7673,prime_12529193,h12529193,True.intro⟩

theorem prime_911 : Nat.Prime 911 := by
  decide +kernel

theorem prime_1301 : Nat.Prime 1301 := by
  decide +kernel

theorem prime_877 : Nat.Prime 877 := by
  decide +kernel

theorem prime_40343 : Nat.Prime 40343 := by
  apply prime_of_checked 40343 5 [2,23,877] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 40343)^((40343-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 40343)^((40343-1)/23)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h877 : (5 : ZMod 40343)^((40343-1)/877)≠1 := power_ne_one [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_877,h877,True.intro⟩

theorem prime_484117 : Nat.Prime 484117 := by
  apply prime_of_checked 484117 11 [2,2,3,40343] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 484117)^((484117-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 484117)^((484117-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h40343 : (11 : ZMod 484117)^((484117-1)/40343)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_40343,h40343,True.intro⟩

theorem prime_2295123174749 : Nat.Prime 2295123174749 := by
  apply prime_of_checked 2295123174749 2 [2,2,911,1301,484117] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2295123174749)^((2295123174749-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h911 : (2 : ZMod 2295123174749)^((2295123174749-1)/911)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1301 : (2 : ZMod 2295123174749)^((2295123174749-1)/1301)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h484117 : (2 : ZMod 2295123174749)^((2295123174749-1)/484117)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_911,h911,prime_1301,h1301,prime_484117,h484117,True.intro⟩

theorem prime_1559 : Nat.Prime 1559 := by
  decide +kernel

theorem prime_5351 : Nat.Prime 5351 := by
  decide +kernel

theorem prime_2097593 : Nat.Prime 2097593 := by
  apply prime_of_checked 2097593 3 [2,2,2,7,7,5351] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2097593)^((2097593-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2097593)^((2097593-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5351 : (3 : ZMod 2097593)^((2097593-1)/5351)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_7,h7,prime_5351,h5351,True.intro⟩

theorem prime_1451945484229 : Nat.Prime 1451945484229 := by
  apply prime_of_checked 1451945484229 2 [2,2,3,37,1559,2097593] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1451945484229)^((1451945484229-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1451945484229)^((1451945484229-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 1451945484229)^((1451945484229-1)/37)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1559 : (2 : ZMod 1451945484229)^((1451945484229-1)/1559)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2097593 : (2 : ZMod 1451945484229)^((1451945484229-1)/2097593)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_37,h37,prime_1559,h1559,prime_2097593,h2097593,True.intro⟩

theorem prime_3863 : Nat.Prime 3863 := by
  decide +kernel

theorem prime_63727 : Nat.Prime 63727 := by
  apply prime_of_checked 63727 6 [2,3,13,19,43] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 63727)^((63727-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 63727)^((63727-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 63727)^((63727-1)/13)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 63727)^((63727-1)/19)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 63727)^((63727-1)/43)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_19,h19,prime_43,h43,True.intro⟩

end A154258.FourthWindowPrimes
