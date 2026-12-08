import Mathlib
import ThreePrime428339C7
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime7706071 : Nat.Prime 7706071 := by
  apply prime_of_checked 7706071 29 [2,3,3,3,5,28541] (by decide +kernel)
  · exact @power_one 7706071 29 (7706071-1) [false,true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (29 : ZMod 7706071)^((7706071-1)/2) ≠ 1 :=
      @power_ne_one 7706071 29 ((7706071-1)/2) [true,true,false,true,false,true,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (29 : ZMod 7706071)^((7706071-1)/3) ≠ 1 :=
      @power_ne_one 7706071 29 ((7706071-1)/3) [false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (29 : ZMod 7706071)^((7706071-1)/5) ≠ 1 :=
      @power_ne_one 7706071 29 ((7706071-1)/5) [false,true,true,true,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h28541 : (29 : ZMod 7706071)^((7706071-1)/28541) ≠ 1 :=
      @power_ne_one 7706071 29 ((7706071-1)/28541) [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime28541,h28541,True.intro⟩

theorem prime9496589 : Nat.Prime 9496589 := by
  apply prime_of_checked 9496589 2 [2,2,2374147] (by decide +kernel)
  · exact @power_one 9496589 2 (9496589-1) [false,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9496589)^((9496589-1)/2) ≠ 1 :=
      @power_ne_one 9496589 2 ((9496589-1)/2) [false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2374147 : (2 : ZMod 9496589)^((9496589-1)/2374147) ≠ 1 :=
      @power_ne_one 9496589 2 ((9496589-1)/2374147) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2374147,h2374147,True.intro⟩

theorem prime9511091 : Nat.Prime 9511091 := by
  apply prime_of_checked 9511091 2 [2,5,951109] (by decide +kernel)
  · exact @power_one 9511091 2 (9511091-1) [false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 9511091)^((9511091-1)/2) ≠ 1 :=
      @power_ne_one 9511091 2 ((9511091-1)/2) [true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 9511091)^((9511091-1)/5) ≠ 1 :=
      @power_ne_one 9511091 2 ((9511091-1)/5) [false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h951109 : (2 : ZMod 9511091)^((9511091-1)/951109) ≠ 1 :=
      @power_ne_one 9511091 2 ((9511091-1)/951109) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime951109,h951109,True.intro⟩

theorem prime11137187 : Nat.Prime 11137187 := by
  apply prime_of_checked 11137187 2 [2,229,24317] (by decide +kernel)
  · exact @power_one 11137187 2 (11137187-1) [false,true,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 11137187)^((11137187-1)/2) ≠ 1 :=
      @power_ne_one 11137187 2 ((11137187-1)/2) [true,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 11137187)^((11137187-1)/229) ≠ 1 :=
      @power_ne_one 11137187 2 ((11137187-1)/229) [false,true,false,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h24317 : (2 : ZMod 11137187)^((11137187-1)/24317) ≠ 1 :=
      @power_ne_one 11137187 2 ((11137187-1)/24317) [false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime229,h229,prime24317,h24317,True.intro⟩

theorem prime11390947 : Nat.Prime 11390947 := by
  apply prime_of_checked 11390947 2 [2,3,7,367,739] (by decide +kernel)
  · exact @power_one 11390947 2 (11390947-1) [false,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 11390947)^((11390947-1)/2) ≠ 1 :=
      @power_ne_one 11390947 2 ((11390947-1)/2) [true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 11390947)^((11390947-1)/3) ≠ 1 :=
      @power_ne_one 11390947 2 ((11390947-1)/3) [false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 11390947)^((11390947-1)/7) ≠ 1 :=
      @power_ne_one 11390947 2 ((11390947-1)/7) [false,true,true,true,false,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h367 : (2 : ZMod 11390947)^((11390947-1)/367) ≠ 1 :=
      @power_ne_one 11390947 2 ((11390947-1)/367) [false,true,true,true,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h739 : (2 : ZMod 11390947)^((11390947-1)/739) ≠ 1 :=
      @power_ne_one 11390947 2 ((11390947-1)/739) [false,true,true,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime367,h367,prime739,h739,True.intro⟩

theorem prime11455363 : Nat.Prime 11455363 := by
  apply prime_of_checked 11455363 3 [2,3,3,636409] (by decide +kernel)
  · exact @power_one 11455363 3 (11455363-1) [false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11455363)^((11455363-1)/2) ≠ 1 :=
      @power_ne_one 11455363 3 ((11455363-1)/2) [true,false,false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 11455363)^((11455363-1)/3) ≠ 1 :=
      @power_ne_one 11455363 3 ((11455363-1)/3) [false,true,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h636409 : (3 : ZMod 11455363)^((11455363-1)/636409) ≠ 1 :=
      @power_ne_one 11455363 3 ((11455363-1)/636409) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime636409,h636409,True.intro⟩

theorem prime11531843 : Nat.Prime 11531843 := by
  apply prime_of_checked 11531843 2 [2,7,823703] (by decide +kernel)
  · exact @power_one 11531843 2 (11531843-1) [false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 11531843)^((11531843-1)/2) ≠ 1 :=
      @power_ne_one 11531843 2 ((11531843-1)/2) [true,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 11531843)^((11531843-1)/7) ≠ 1 :=
      @power_ne_one 11531843 2 ((11531843-1)/7) [false,true,true,true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h823703 : (2 : ZMod 11531843)^((11531843-1)/823703) ≠ 1 :=
      @power_ne_one 11531843 2 ((11531843-1)/823703) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime823703,h823703,True.intro⟩

theorem prime11859049 : Nat.Prime 11859049 := by
  apply prime_of_checked 11859049 7 [2,2,2,3,3,3,3,18301] (by decide +kernel)
  · exact @power_one 11859049 7 (11859049-1) [false,false,false,true,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 11859049)^((11859049-1)/2) ≠ 1 :=
      @power_ne_one 11859049 7 ((11859049-1)/2) [false,false,true,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 11859049)^((11859049-1)/3) ≠ 1 :=
      @power_ne_one 11859049 7 ((11859049-1)/3) [false,false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h18301 : (7 : ZMod 11859049)^((11859049-1)/18301) ≠ 1 :=
      @power_ne_one 11859049 7 ((11859049-1)/18301) [false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime18301,h18301,True.intro⟩

theorem prime16376201 : Nat.Prime 16376201 := by
  apply prime_of_checked 16376201 6 [2,2,2,5,5,37,2213] (by decide +kernel)
  · exact @power_one 16376201 6 (16376201-1) [false,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 16376201)^((16376201-1)/2) ≠ 1 :=
      @power_ne_one 16376201 6 ((16376201-1)/2) [false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 16376201)^((16376201-1)/5) ≠ 1 :=
      @power_ne_one 16376201 6 ((16376201-1)/5) [false,false,false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 16376201)^((16376201-1)/37) ≠ 1 :=
      @power_ne_one 16376201 6 ((16376201-1)/37) [false,false,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2213 : (6 : ZMod 16376201)^((16376201-1)/2213) ≠ 1 :=
      @power_ne_one 16376201 6 ((16376201-1)/2213) [false,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime37,h37,prime2213,h2213,True.intro⟩

theorem prime17587643 : Nat.Prime 17587643 := by
  apply prime_of_checked 17587643 2 [2,61,144161] (by decide +kernel)
  · exact @power_one 17587643 2 (17587643-1) [false,true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 17587643)^((17587643-1)/2) ≠ 1 :=
      @power_ne_one 17587643 2 ((17587643-1)/2) [true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 17587643)^((17587643-1)/61) ≠ 1 :=
      @power_ne_one 17587643 2 ((17587643-1)/61) [false,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h144161 : (2 : ZMod 17587643)^((17587643-1)/144161) ≠ 1 :=
      @power_ne_one 17587643 2 ((17587643-1)/144161) [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime61,h61,prime144161,h144161,True.intro⟩

theorem prime17641693 : Nat.Prime 17641693 := by
  apply prime_of_checked 17641693 2 [2,2,3,3,3,379,431] (by decide +kernel)
  · exact @power_one 17641693 2 (17641693-1) [false,false,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 17641693)^((17641693-1)/2) ≠ 1 :=
      @power_ne_one 17641693 2 ((17641693-1)/2) [false,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 17641693)^((17641693-1)/3) ≠ 1 :=
      @power_ne_one 17641693 2 ((17641693-1)/3) [false,false,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h379 : (2 : ZMod 17641693)^((17641693-1)/379) ≠ 1 :=
      @power_ne_one 17641693 2 ((17641693-1)/379) [false,false,true,false,true,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h431 : (2 : ZMod 17641693)^((17641693-1)/431) ≠ 1 :=
      @power_ne_one 17641693 2 ((17641693-1)/431) [false,false,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime379,h379,prime431,h431,True.intro⟩

theorem prime19022183 : Nat.Prime 19022183 := by
  apply prime_of_checked 19022183 5 [2,9511091] (by decide +kernel)
  · exact @power_one 19022183 5 (19022183-1) [false,true,true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 19022183)^((19022183-1)/2) ≠ 1 :=
      @power_ne_one 19022183 5 ((19022183-1)/2) [true,true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9511091 : (5 : ZMod 19022183)^((19022183-1)/9511091) ≠ 1 :=
      @power_ne_one 19022183 5 ((19022183-1)/9511091) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime9511091,h9511091,True.intro⟩

theorem prime20230381 : Nat.Prime 20230381 := by
  apply prime_of_checked 20230381 6 [2,2,3,3,5,167,673] (by decide +kernel)
  · exact @power_one 20230381 6 (20230381-1) [false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 20230381)^((20230381-1)/2) ≠ 1 :=
      @power_ne_one 20230381 6 ((20230381-1)/2) [false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 20230381)^((20230381-1)/3) ≠ 1 :=
      @power_ne_one 20230381 6 ((20230381-1)/3) [false,false,true,false,false,true,false,true,true,false,true,false,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 20230381)^((20230381-1)/5) ≠ 1 :=
      @power_ne_one 20230381 6 ((20230381-1)/5) [false,false,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (6 : ZMod 20230381)^((20230381-1)/167) ≠ 1 :=
      @power_ne_one 20230381 6 ((20230381-1)/167) [false,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h673 : (6 : ZMod 20230381)^((20230381-1)/673) ≠ 1 :=
      @power_ne_one 20230381 6 ((20230381-1)/673) [false,false,true,true,false,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime167,h167,prime673,h673,True.intro⟩

theorem prime20935657 : Nat.Prime 20935657 := by
  apply prime_of_checked 20935657 5 [2,2,2,3,3,7,41539] (by decide +kernel)
  · exact @power_one 20935657 5 (20935657-1) [false,false,false,true,false,true,true,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 20935657)^((20935657-1)/2) ≠ 1 :=
      @power_ne_one 20935657 5 ((20935657-1)/2) [false,false,true,false,true,true,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 20935657)^((20935657-1)/3) ≠ 1 :=
      @power_ne_one 20935657 5 ((20935657-1)/3) [false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 20935657)^((20935657-1)/7) ≠ 1 :=
      @power_ne_one 20935657 5 ((20935657-1)/7) [false,false,false,true,true,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41539 : (5 : ZMod 20935657)^((20935657-1)/41539) ≠ 1 :=
      @power_ne_one 20935657 5 ((20935657-1)/41539) [false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime41539,h41539,True.intro⟩

theorem prime21354083 : Nat.Prime 21354083 := by
  apply prime_of_checked 21354083 2 [2,173,61717] (by decide +kernel)
  · exact @power_one 21354083 2 (21354083-1) [false,true,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 21354083)^((21354083-1)/2) ≠ 1 :=
      @power_ne_one 21354083 2 ((21354083-1)/2) [true,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 21354083)^((21354083-1)/173) ≠ 1 :=
      @power_ne_one 21354083 2 ((21354083-1)/173) [false,true,false,true,false,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61717 : (2 : ZMod 21354083)^((21354083-1)/61717) ≠ 1 :=
      @power_ne_one 21354083 2 ((21354083-1)/61717) [false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime173,h173,prime61717,h61717,True.intro⟩

theorem prime23160083 : Nat.Prime 23160083 := by
  apply prime_of_checked 23160083 2 [2,11,1052731] (by decide +kernel)
  · exact @power_one 23160083 2 (23160083-1) [false,true,false,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 23160083)^((23160083-1)/2) ≠ 1 :=
      @power_ne_one 23160083 2 ((23160083-1)/2) [true,false,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 23160083)^((23160083-1)/11) ≠ 1 :=
      @power_ne_one 23160083 2 ((23160083-1)/11) [false,true,true,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1052731 : (2 : ZMod 23160083)^((23160083-1)/1052731) ≠ 1 :=
      @power_ne_one 23160083 2 ((23160083-1)/1052731) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime1052731,h1052731,True.intro⟩

theorem prime25214201 : Nat.Prime 25214201 := by
  apply prime_of_checked 25214201 3 [2,2,2,5,5,11,73,157] (by decide +kernel)
  · exact @power_one 25214201 3 (25214201-1) [false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 25214201)^((25214201-1)/2) ≠ 1 :=
      @power_ne_one 25214201 3 ((25214201-1)/2) [false,false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 25214201)^((25214201-1)/5) ≠ 1 :=
      @power_ne_one 25214201 3 ((25214201-1)/5) [false,false,false,true,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 25214201)^((25214201-1)/11) ≠ 1 :=
      @power_ne_one 25214201 3 ((25214201-1)/11) [false,false,false,true,false,true,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 25214201)^((25214201-1)/73) ≠ 1 :=
      @power_ne_one 25214201 3 ((25214201-1)/73) [false,false,false,true,true,true,false,false,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (3 : ZMod 25214201)^((25214201-1)/157) ≠ 1 :=
      @power_ne_one 25214201 3 ((25214201-1)/157) [false,false,false,true,true,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime11,h11,prime73,h73,prime157,h157,True.intro⟩

theorem prime25833919 : Nat.Prime 25833919 := by
  apply prime_of_checked 25833919 6 [2,3,11,37,71,149] (by decide +kernel)
  · exact @power_one 25833919 6 (25833919-1) [false,true,true,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 25833919)^((25833919-1)/2) ≠ 1 :=
      @power_ne_one 25833919 6 ((25833919-1)/2) [true,true,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 25833919)^((25833919-1)/3) ≠ 1 :=
      @power_ne_one 25833919 6 ((25833919-1)/3) [false,true,false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 25833919)^((25833919-1)/11) ≠ 1 :=
      @power_ne_one 25833919 6 ((25833919-1)/11) [false,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 25833919)^((25833919-1)/37) ≠ 1 :=
      @power_ne_one 25833919 6 ((25833919-1)/37) [false,true,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (6 : ZMod 25833919)^((25833919-1)/71) ≠ 1 :=
      @power_ne_one 25833919 6 ((25833919-1)/71) [false,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (6 : ZMod 25833919)^((25833919-1)/149) ≠ 1 :=
      @power_ne_one 25833919 6 ((25833919-1)/149) [false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime37,h37,prime71,h71,prime149,h149,True.intro⟩

theorem prime26444437 : Nat.Prime 26444437 := by
  apply prime_of_checked 26444437 5 [2,2,3,431,5113] (by decide +kernel)
  · exact @power_one 26444437 5 (26444437-1) [false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 26444437)^((26444437-1)/2) ≠ 1 :=
      @power_ne_one 26444437 5 ((26444437-1)/2) [false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 26444437)^((26444437-1)/3) ≠ 1 :=
      @power_ne_one 26444437 5 ((26444437-1)/3) [false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h431 : (5 : ZMod 26444437)^((26444437-1)/431) ≠ 1 :=
      @power_ne_one 26444437 5 ((26444437-1)/431) [false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5113 : (5 : ZMod 26444437)^((26444437-1)/5113) ≠ 1 :=
      @power_ne_one 26444437 5 ((26444437-1)/5113) [false,false,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime431,h431,prime5113,h5113,True.intro⟩

theorem prime26598181 : Nat.Prime 26598181 := by
  apply prime_of_checked 26598181 6 [2,2,3,5,7,7,83,109] (by decide +kernel)
  · exact @power_one 26598181 6 (26598181-1) [false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 26598181)^((26598181-1)/2) ≠ 1 :=
      @power_ne_one 26598181 6 ((26598181-1)/2) [false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 26598181)^((26598181-1)/3) ≠ 1 :=
      @power_ne_one 26598181 6 ((26598181-1)/3) [false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 26598181)^((26598181-1)/5) ≠ 1 :=
      @power_ne_one 26598181 6 ((26598181-1)/5) [false,false,true,false,true,false,true,true,true,true,false,true,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 26598181)^((26598181-1)/7) ≠ 1 :=
      @power_ne_one 26598181 6 ((26598181-1)/7) [false,false,true,true,true,true,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (6 : ZMod 26598181)^((26598181-1)/83) ≠ 1 :=
      @power_ne_one 26598181 6 ((26598181-1)/83) [false,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (6 : ZMod 26598181)^((26598181-1)/109) ≠ 1 :=
      @power_ne_one 26598181 6 ((26598181-1)/109) [false,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime83,h83,prime109,h109,True.intro⟩

theorem prime28131473 : Nat.Prime 28131473 := by
  apply prime_of_checked 28131473 3 [2,2,2,2,281,6257] (by decide +kernel)
  · exact @power_one 28131473 3 (28131473-1) [false,false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 28131473)^((28131473-1)/2) ≠ 1 :=
      @power_ne_one 28131473 3 ((28131473-1)/2) [false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h281 : (3 : ZMod 28131473)^((28131473-1)/281) ≠ 1 :=
      @power_ne_one 28131473 3 ((28131473-1)/281) [false,false,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6257 : (3 : ZMod 28131473)^((28131473-1)/6257) ≠ 1 :=
      @power_ne_one 28131473 3 ((28131473-1)/6257) [false,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime281,h281,prime6257,h6257,True.intro⟩

theorem prime29039929 : Nat.Prime 29039929 := by
  apply prime_of_checked 29039929 11 [2,2,2,3,467,2591] (by decide +kernel)
  · exact @power_one 29039929 11 (29039929-1) [false,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 29039929)^((29039929-1)/2) ≠ 1 :=
      @power_ne_one 29039929 11 ((29039929-1)/2) [false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 29039929)^((29039929-1)/3) ≠ 1 :=
      @power_ne_one 29039929 11 ((29039929-1)/3) [false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h467 : (11 : ZMod 29039929)^((29039929-1)/467) ≠ 1 :=
      @power_ne_one 29039929 11 ((29039929-1)/467) [false,false,false,true,false,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2591 : (11 : ZMod 29039929)^((29039929-1)/2591) ≠ 1 :=
      @power_ne_one 29039929 11 ((29039929-1)/2591) [false,false,false,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime467,h467,prime2591,h2591,True.intro⟩

theorem prime29911631 : Nat.Prime 29911631 := by
  apply prime_of_checked 29911631 14 [2,5,7,427309] (by decide +kernel)
  · exact @power_one 29911631 14 (29911631-1) [false,true,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 29911631)^((29911631-1)/2) ≠ 1 :=
      @power_ne_one 29911631 14 ((29911631-1)/2) [true,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 29911631)^((29911631-1)/5) ≠ 1 :=
      @power_ne_one 29911631 14 ((29911631-1)/5) [false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (14 : ZMod 29911631)^((29911631-1)/7) ≠ 1 :=
      @power_ne_one 29911631 14 ((29911631-1)/7) [false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h427309 : (14 : ZMod 29911631)^((29911631-1)/427309) ≠ 1 :=
      @power_ne_one 29911631 14 ((29911631-1)/427309) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime427309,h427309,True.intro⟩

theorem prime31107511 : Nat.Prime 31107511 := by
  apply prime_of_checked 31107511 3 [2,3,3,3,5,7,109,151] (by decide +kernel)
  · exact @power_one 31107511 3 (31107511-1) [false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 31107511)^((31107511-1)/2) ≠ 1 :=
      @power_ne_one 31107511 3 ((31107511-1)/2) [true,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 31107511)^((31107511-1)/3) ≠ 1 :=
      @power_ne_one 31107511 3 ((31107511-1)/3) [false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 31107511)^((31107511-1)/5) ≠ 1 :=
      @power_ne_one 31107511 3 ((31107511-1)/5) [false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 31107511)^((31107511-1)/7) ≠ 1 :=
      @power_ne_one 31107511 3 ((31107511-1)/7) [false,true,false,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 31107511)^((31107511-1)/109) ≠ 1 :=
      @power_ne_one 31107511 3 ((31107511-1)/109) [false,true,true,true,false,false,true,true,false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 31107511)^((31107511-1)/151) ≠ 1 :=
      @power_ne_one 31107511 3 ((31107511-1)/151) [false,true,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime109,h109,prime151,h151,True.intro⟩

theorem prime31352179 : Nat.Prime 31352179 := by
  apply prime_of_checked 31352179 3 [2,3,11,13,36541] (by decide +kernel)
  · exact @power_one 31352179 3 (31352179-1) [false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 31352179)^((31352179-1)/2) ≠ 1 :=
      @power_ne_one 31352179 3 ((31352179-1)/2) [true,false,false,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 31352179)^((31352179-1)/3) ≠ 1 :=
      @power_ne_one 31352179 3 ((31352179-1)/3) [false,true,true,false,false,true,false,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 31352179)^((31352179-1)/11) ≠ 1 :=
      @power_ne_one 31352179 3 ((31352179-1)/11) [false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 31352179)^((31352179-1)/13) ≠ 1 :=
      @power_ne_one 31352179 3 ((31352179-1)/13) [false,true,false,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h36541 : (3 : ZMod 31352179)^((31352179-1)/36541) ≠ 1 :=
      @power_ne_one 31352179 3 ((31352179-1)/36541) [false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime13,h13,prime36541,h36541,True.intro⟩

theorem prime32752403 : Nat.Prime 32752403 := by
  apply prime_of_checked 32752403 2 [2,16376201] (by decide +kernel)
  · exact @power_one 32752403 2 (32752403-1) [false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 32752403)^((32752403-1)/2) ≠ 1 :=
      @power_ne_one 32752403 2 ((32752403-1)/2) [true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16376201 : (2 : ZMod 32752403)^((32752403-1)/16376201) ≠ 1 :=
      @power_ne_one 32752403 2 ((32752403-1)/16376201) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime16376201,h16376201,True.intro⟩

theorem prime37352059 : Nat.Prime 37352059 := by
  apply prime_of_checked 37352059 2 [2,3,29,214667] (by decide +kernel)
  · exact @power_one 37352059 2 (37352059-1) [false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 37352059)^((37352059-1)/2) ≠ 1 :=
      @power_ne_one 37352059 2 ((37352059-1)/2) [true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 37352059)^((37352059-1)/3) ≠ 1 :=
      @power_ne_one 37352059 2 ((37352059-1)/3) [false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 37352059)^((37352059-1)/29) ≠ 1 :=
      @power_ne_one 37352059 2 ((37352059-1)/29) [false,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h214667 : (2 : ZMod 37352059)^((37352059-1)/214667) ≠ 1 :=
      @power_ne_one 37352059 2 ((37352059-1)/214667) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime29,h29,prime214667,h214667,True.intro⟩

theorem prime41300687 : Nat.Prime 41300687 := by
  apply prime_of_checked 41300687 5 [2,7,23,47,2729] (by decide +kernel)
  · exact @power_one 41300687 5 (41300687-1) [false,true,true,true,false,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 41300687)^((41300687-1)/2) ≠ 1 :=
      @power_ne_one 41300687 5 ((41300687-1)/2) [true,true,true,false,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 41300687)^((41300687-1)/7) ≠ 1 :=
      @power_ne_one 41300687 5 ((41300687-1)/7) [false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 41300687)^((41300687-1)/23) ≠ 1 :=
      @power_ne_one 41300687 5 ((41300687-1)/23) [false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 41300687)^((41300687-1)/47) ≠ 1 :=
      @power_ne_one 41300687 5 ((41300687-1)/47) [false,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2729 : (5 : ZMod 41300687)^((41300687-1)/2729) ≠ 1 :=
      @power_ne_one 41300687 5 ((41300687-1)/2729) [false,true,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime23,h23,prime47,h47,prime2729,h2729,True.intro⟩

theorem prime42088687 : Nat.Prime 42088687 := by
  apply prime_of_checked 42088687 3 [2,3,19,29,29,439] (by decide +kernel)
  · exact @power_one 42088687 3 (42088687-1) [false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 42088687)^((42088687-1)/2) ≠ 1 :=
      @power_ne_one 42088687 3 ((42088687-1)/2) [true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 42088687)^((42088687-1)/3) ≠ 1 :=
      @power_ne_one 42088687 3 ((42088687-1)/3) [false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 42088687)^((42088687-1)/19) ≠ 1 :=
      @power_ne_one 42088687 3 ((42088687-1)/19) [false,true,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 42088687)^((42088687-1)/29) ≠ 1 :=
      @power_ne_one 42088687 3 ((42088687-1)/29) [false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h439 : (3 : ZMod 42088687)^((42088687-1)/439) ≠ 1 :=
      @power_ne_one 42088687 3 ((42088687-1)/439) [false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime19,h19,prime29,h29,prime29,h29,prime439,h439,True.intro⟩

theorem prime45667883 : Nat.Prime 45667883 := by
  apply prime_of_checked 45667883 6 [2,13,17,277,373] (by decide +kernel)
  · exact @power_one 45667883 6 (45667883-1) [false,true,false,true,false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 45667883)^((45667883-1)/2) ≠ 1 :=
      @power_ne_one 45667883 6 ((45667883-1)/2) [true,false,true,false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 45667883)^((45667883-1)/13) ≠ 1 :=
      @power_ne_one 45667883 6 ((45667883-1)/13) [false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 45667883)^((45667883-1)/17) ≠ 1 :=
      @power_ne_one 45667883 6 ((45667883-1)/17) [false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (6 : ZMod 45667883)^((45667883-1)/277) ≠ 1 :=
      @power_ne_one 45667883 6 ((45667883-1)/277) [false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h373 : (6 : ZMod 45667883)^((45667883-1)/373) ≠ 1 :=
      @power_ne_one 45667883 6 ((45667883-1)/373) [false,true,false,false,false,false,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime17,h17,prime277,h277,prime373,h373,True.intro⟩

theorem prime49144477 : Nat.Prime 49144477 := by
  apply prime_of_checked 49144477 5 [2,2,3,73,56101] (by decide +kernel)
  · exact @power_one 49144477 5 (49144477-1) [false,false,true,true,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 49144477)^((49144477-1)/2) ≠ 1 :=
      @power_ne_one 49144477 5 ((49144477-1)/2) [false,true,true,true,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 49144477)^((49144477-1)/3) ≠ 1 :=
      @power_ne_one 49144477 5 ((49144477-1)/3) [false,false,true,false,true,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 49144477)^((49144477-1)/73) ≠ 1 :=
      @power_ne_one 49144477 5 ((49144477-1)/73) [false,false,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h56101 : (5 : ZMod 49144477)^((49144477-1)/56101) ≠ 1 :=
      @power_ne_one 49144477 5 ((49144477-1)/56101) [false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime73,h73,prime56101,h56101,True.intro⟩

theorem prime50834549 : Nat.Prime 50834549 := by
  apply prime_of_checked 50834549 2 [2,2,109,116593] (by decide +kernel)
  · exact @power_one 50834549 2 (50834549-1) [false,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 50834549)^((50834549-1)/2) ≠ 1 :=
      @power_ne_one 50834549 2 ((50834549-1)/2) [false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 50834549)^((50834549-1)/109) ≠ 1 :=
      @power_ne_one 50834549 2 ((50834549-1)/109) [false,false,true,false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h116593 : (2 : ZMod 50834549)^((50834549-1)/116593) ≠ 1 :=
      @power_ne_one 50834549 2 ((50834549-1)/116593) [false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime109,h109,prime116593,h116593,True.intro⟩

theorem prime53743279 : Nat.Prime 53743279 := by
  apply prime_of_checked 53743279 3 [2,3,47,190579] (by decide +kernel)
  · exact @power_one 53743279 3 (53743279-1) [false,true,true,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 53743279)^((53743279-1)/2) ≠ 1 :=
      @power_ne_one 53743279 3 ((53743279-1)/2) [true,true,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 53743279)^((53743279-1)/3) ≠ 1 :=
      @power_ne_one 53743279 3 ((53743279-1)/3) [false,true,false,true,true,true,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 53743279)^((53743279-1)/47) ≠ 1 :=
      @power_ne_one 53743279 3 ((53743279-1)/47) [false,true,false,false,true,true,false,true,false,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h190579 : (3 : ZMod 53743279)^((53743279-1)/190579) ≠ 1 :=
      @power_ne_one 53743279 3 ((53743279-1)/190579) [false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime47,h47,prime190579,h190579,True.intro⟩

theorem prime53822911 : Nat.Prime 53822911 := by
  apply prime_of_checked 53822911 3 [2,3,5,557,3221] (by decide +kernel)
  · exact @power_one 53822911 3 (53822911-1) [false,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 53822911)^((53822911-1)/2) ≠ 1 :=
      @power_ne_one 53822911 3 ((53822911-1)/2) [true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 53822911)^((53822911-1)/3) ≠ 1 :=
      @power_ne_one 53822911 3 ((53822911-1)/3) [false,true,false,true,false,true,true,true,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 53822911)^((53822911-1)/5) ≠ 1 :=
      @power_ne_one 53822911 3 ((53822911-1)/5) [false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (3 : ZMod 53822911)^((53822911-1)/557) ≠ 1 :=
      @power_ne_one 53822911 3 ((53822911-1)/557) [false,true,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3221 : (3 : ZMod 53822911)^((53822911-1)/3221) ≠ 1 :=
      @power_ne_one 53822911 3 ((53822911-1)/3221) [false,true,true,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime557,h557,prime3221,h3221,True.intro⟩

theorem prime62403947 : Nat.Prime 62403947 := by
  apply prime_of_checked 62403947 2 [2,11,59,131,367] (by decide +kernel)
  · exact @power_one 62403947 2 (62403947-1) [false,true,false,true,false,true,true,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 62403947)^((62403947-1)/2) ≠ 1 :=
      @power_ne_one 62403947 2 ((62403947-1)/2) [true,false,true,false,true,true,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 62403947)^((62403947-1)/11) ≠ 1 :=
      @power_ne_one 62403947 2 ((62403947-1)/11) [false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 62403947)^((62403947-1)/59) ≠ 1 :=
      @power_ne_one 62403947 2 ((62403947-1)/59) [false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (2 : ZMod 62403947)^((62403947-1)/131) ≠ 1 :=
      @power_ne_one 62403947 2 ((62403947-1)/131) [false,true,true,true,false,false,true,true,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h367 : (2 : ZMod 62403947)^((62403947-1)/367) ≠ 1 :=
      @power_ne_one 62403947 2 ((62403947-1)/367) [false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime59,h59,prime131,h131,prime367,h367,True.intro⟩

theorem prime65874059 : Nat.Prime 65874059 := by
  apply prime_of_checked 65874059 2 [2,97,339557] (by decide +kernel)
  · exact @power_one 65874059 2 (65874059-1) [false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 65874059)^((65874059-1)/2) ≠ 1 :=
      @power_ne_one 65874059 2 ((65874059-1)/2) [true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 65874059)^((65874059-1)/97) ≠ 1 :=
      @power_ne_one 65874059 2 ((65874059-1)/97) [false,true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h339557 : (2 : ZMod 65874059)^((65874059-1)/339557) ≠ 1 :=
      @power_ne_one 65874059 2 ((65874059-1)/339557) [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime97,h97,prime339557,h339557,True.intro⟩

theorem prime71715473 : Nat.Prime 71715473 := by
  apply prime_of_checked 71715473 3 [2,2,2,2,23,23,37,229] (by decide +kernel)
  · exact @power_one 71715473 3 (71715473-1) [false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 71715473)^((71715473-1)/2) ≠ 1 :=
      @power_ne_one 71715473 3 ((71715473-1)/2) [false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 71715473)^((71715473-1)/23) ≠ 1 :=
      @power_ne_one 71715473 3 ((71715473-1)/23) [false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 71715473)^((71715473-1)/37) ≠ 1 :=
      @power_ne_one 71715473 3 ((71715473-1)/37) [false,false,false,false,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (3 : ZMod 71715473)^((71715473-1)/229) ≠ 1 :=
      @power_ne_one 71715473 3 ((71715473-1)/229) [false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime23,h23,prime23,h23,prime37,h37,prime229,h229,True.intro⟩

theorem prime73981571 : Nat.Prime 73981571 := by
  apply prime_of_checked 73981571 2 [2,5,13,23,109,227] (by decide +kernel)
  · exact @power_one 73981571 2 (73981571-1) [false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 73981571)^((73981571-1)/2) ≠ 1 :=
      @power_ne_one 73981571 2 ((73981571-1)/2) [true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 73981571)^((73981571-1)/5) ≠ 1 :=
      @power_ne_one 73981571 2 ((73981571-1)/5) [false,true,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 73981571)^((73981571-1)/13) ≠ 1 :=
      @power_ne_one 73981571 2 ((73981571-1)/13) [false,true,false,true,false,false,false,false,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 73981571)^((73981571-1)/23) ≠ 1 :=
      @power_ne_one 73981571 2 ((73981571-1)/23) [false,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 73981571)^((73981571-1)/109) ≠ 1 :=
      @power_ne_one 73981571 2 ((73981571-1)/109) [false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h227 : (2 : ZMod 73981571)^((73981571-1)/227) ≠ 1 :=
      @power_ne_one 73981571 2 ((73981571-1)/227) [false,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime23,h23,prime109,h109,prime227,h227,True.intro⟩

theorem prime102892289 : Nat.Prime 102892289 := by
  apply prime_of_checked 102892289 3 [2,2,2,2,2,2,2,2,41,9803] (by decide +kernel)
  · exact @power_one 102892289 3 (102892289-1) [false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 102892289)^((102892289-1)/2) ≠ 1 :=
      @power_ne_one 102892289 3 ((102892289-1)/2) [false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 102892289)^((102892289-1)/41) ≠ 1 :=
      @power_ne_one 102892289 3 ((102892289-1)/41) [false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9803 : (3 : ZMod 102892289)^((102892289-1)/9803) ≠ 1 :=
      @power_ne_one 102892289 3 ((102892289-1)/9803) [false,false,false,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime41,h41,prime9803,h9803,True.intro⟩

theorem prime105809779 : Nat.Prime 105809779 := by
  apply prime_of_checked 105809779 2 [2,3,3,2377,2473] (by decide +kernel)
  · exact @power_one 105809779 2 (105809779-1) [false,true,false,false,true,true,true,false,true,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 105809779)^((105809779-1)/2) ≠ 1 :=
      @power_ne_one 105809779 2 ((105809779-1)/2) [true,false,false,true,true,true,false,true,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 105809779)^((105809779-1)/3) ≠ 1 :=
      @power_ne_one 105809779 2 ((105809779-1)/3) [false,true,true,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2377 : (2 : ZMod 105809779)^((105809779-1)/2377) ≠ 1 :=
      @power_ne_one 105809779 2 ((105809779-1)/2377) [false,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2473 : (2 : ZMod 105809779)^((105809779-1)/2473) ≠ 1 :=
      @power_ne_one 105809779 2 ((105809779-1)/2473) [false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime2377,h2377,prime2473,h2473,True.intro⟩

end A154258.ThreePrime428339
