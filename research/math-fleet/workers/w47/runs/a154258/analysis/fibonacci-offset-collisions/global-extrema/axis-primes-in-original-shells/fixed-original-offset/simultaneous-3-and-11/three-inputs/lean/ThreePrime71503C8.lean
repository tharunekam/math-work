import Mathlib
import ThreePrime71503C7
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime1278169507 : Nat.Prime 1278169507 := by
  apply prime_of_checked 1278169507 2 [2,3,3,41,1731937] (by decide +kernel)
  · exact @power_one 1278169507 2 (1278169507-1) [false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1278169507)^((1278169507-1)/2) ≠ 1 :=
      @power_ne_one 1278169507 2 ((1278169507-1)/2) [true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1278169507)^((1278169507-1)/3) ≠ 1 :=
      @power_ne_one 1278169507 2 ((1278169507-1)/3) [false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 1278169507)^((1278169507-1)/41) ≠ 1 :=
      @power_ne_one 1278169507 2 ((1278169507-1)/41) [false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1731937 : (2 : ZMod 1278169507)^((1278169507-1)/1731937) ≠ 1 :=
      @power_ne_one 1278169507 2 ((1278169507-1)/1731937) [false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime41,h41,prime1731937,h1731937,True.intro⟩

theorem prime2141091863 : Nat.Prime 2141091863 := by
  apply prime_of_checked 2141091863 5 [2,7,13,43,47,5821] (by decide +kernel)
  · exact @power_one 2141091863 5 (2141091863-1) [false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2141091863)^((2141091863-1)/2) ≠ 1 :=
      @power_ne_one 2141091863 5 ((2141091863-1)/2) [true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2141091863)^((2141091863-1)/7) ≠ 1 :=
      @power_ne_one 2141091863 5 ((2141091863-1)/7) [false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 2141091863)^((2141091863-1)/13) ≠ 1 :=
      @power_ne_one 2141091863 5 ((2141091863-1)/13) [false,true,true,true,false,true,true,true,false,false,true,true,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 2141091863)^((2141091863-1)/43) ≠ 1 :=
      @power_ne_one 2141091863 5 ((2141091863-1)/43) [false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 2141091863)^((2141091863-1)/47) ≠ 1 :=
      @power_ne_one 2141091863 5 ((2141091863-1)/47) [false,true,false,true,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5821 : (5 : ZMod 2141091863)^((2141091863-1)/5821) ≠ 1 :=
      @power_ne_one 2141091863 5 ((2141091863-1)/5821) [false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime13,h13,prime43,h43,prime47,h47,prime5821,h5821,True.intro⟩

theorem prime2141443211 : Nat.Prime 2141443211 := by
  apply prime_of_checked 2141443211 6 [2,5,12379,17299] (by decide +kernel)
  · exact @power_one 2141443211 6 (2141443211-1) [false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 2141443211)^((2141443211-1)/2) ≠ 1 :=
      @power_ne_one 2141443211 6 ((2141443211-1)/2) [true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2141443211)^((2141443211-1)/5) ≠ 1 :=
      @power_ne_one 2141443211 6 ((2141443211-1)/5) [false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12379 : (6 : ZMod 2141443211)^((2141443211-1)/12379) ≠ 1 :=
      @power_ne_one 2141443211 6 ((2141443211-1)/12379) [false,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17299 : (6 : ZMod 2141443211)^((2141443211-1)/17299) ≠ 1 :=
      @power_ne_one 2141443211 6 ((2141443211-1)/17299) [false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime12379,h12379,prime17299,h17299,True.intro⟩

theorem prime2422355213 : Nat.Prime 2422355213 := by
  apply prime_of_checked 2422355213 2 [2,2,59,10264217] (by decide +kernel)
  · exact @power_one 2422355213 2 (2422355213-1) [false,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2422355213)^((2422355213-1)/2) ≠ 1 :=
      @power_ne_one 2422355213 2 ((2422355213-1)/2) [false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2422355213)^((2422355213-1)/59) ≠ 1 :=
      @power_ne_one 2422355213 2 ((2422355213-1)/59) [false,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10264217 : (2 : ZMod 2422355213)^((2422355213-1)/10264217) ≠ 1 :=
      @power_ne_one 2422355213 2 ((2422355213-1)/10264217) [false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime59,h59,prime10264217,h10264217,True.intro⟩

theorem prime2555666369 : Nat.Prime 2555666369 := by
  apply prime_of_checked 2555666369 3 [2,2,2,2,2,2,37,1079251] (by decide +kernel)
  · exact @power_one 2555666369 3 (2555666369-1) [false,false,false,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2555666369)^((2555666369-1)/2) ≠ 1 :=
      @power_ne_one 2555666369 3 ((2555666369-1)/2) [false,false,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 2555666369)^((2555666369-1)/37) ≠ 1 :=
      @power_ne_one 2555666369 3 ((2555666369-1)/37) [false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1079251 : (3 : ZMod 2555666369)^((2555666369-1)/1079251) ≠ 1 :=
      @power_ne_one 2555666369 3 ((2555666369-1)/1079251) [false,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime37,h37,prime1079251,h1079251,True.intro⟩

theorem prime2556139139 : Nat.Prime 2556139139 := by
  apply prime_of_checked 2556139139 2 [2,7,182581367] (by decide +kernel)
  · exact @power_one 2556139139 2 (2556139139-1) [false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2556139139)^((2556139139-1)/2) ≠ 1 :=
      @power_ne_one 2556139139 2 ((2556139139-1)/2) [true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2556139139)^((2556139139-1)/7) ≠ 1 :=
      @power_ne_one 2556139139 2 ((2556139139-1)/7) [false,true,true,true,false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h182581367 : (2 : ZMod 2556139139)^((2556139139-1)/182581367) ≠ 1 :=
      @power_ne_one 2556139139 2 ((2556139139-1)/182581367) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime182581367,h182581367,True.intro⟩

theorem prime2556339281 : Nat.Prime 2556339281 := by
  apply prime_of_checked 2556339281 3 [2,2,2,2,5,11,269,10799] (by decide +kernel)
  · exact @power_one 2556339281 3 (2556339281-1) [false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2556339281)^((2556339281-1)/2) ≠ 1 :=
      @power_ne_one 2556339281 3 ((2556339281-1)/2) [false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2556339281)^((2556339281-1)/5) ≠ 1 :=
      @power_ne_one 2556339281 3 ((2556339281-1)/5) [false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 2556339281)^((2556339281-1)/11) ≠ 1 :=
      @power_ne_one 2556339281 3 ((2556339281-1)/11) [false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h269 : (3 : ZMod 2556339281)^((2556339281-1)/269) ≠ 1 :=
      @power_ne_one 2556339281 3 ((2556339281-1)/269) [false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10799 : (3 : ZMod 2556339281)^((2556339281-1)/10799) ≠ 1 :=
      @power_ne_one 2556339281 3 ((2556339281-1)/10799) [false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime269,h269,prime10799,h10799,True.intro⟩

theorem prime2960509303 : Nat.Prime 2960509303 := by
  apply prime_of_checked 2960509303 3 [2,3,3,17,67,197,733] (by decide +kernel)
  · exact @power_one 2960509303 3 (2960509303-1) [false,true,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2960509303)^((2960509303-1)/2) ≠ 1 :=
      @power_ne_one 2960509303 3 ((2960509303-1)/2) [true,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2960509303)^((2960509303-1)/3) ≠ 1 :=
      @power_ne_one 2960509303 3 ((2960509303-1)/3) [false,true,false,false,true,false,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2960509303)^((2960509303-1)/17) ≠ 1 :=
      @power_ne_one 2960509303 3 ((2960509303-1)/17) [false,true,true,false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 2960509303)^((2960509303-1)/67) ≠ 1 :=
      @power_ne_one 2960509303 3 ((2960509303-1)/67) [false,true,false,false,true,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (3 : ZMod 2960509303)^((2960509303-1)/197) ≠ 1 :=
      @power_ne_one 2960509303 3 ((2960509303-1)/197) [false,true,true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h733 : (3 : ZMod 2960509303)^((2960509303-1)/733) ≠ 1 :=
      @power_ne_one 2960509303 3 ((2960509303-1)/733) [false,true,true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime17,h17,prime67,h67,prime197,h197,prime733,h733,True.intro⟩

theorem prime2962369777 : Nat.Prime 2962369777 := by
  apply prime_of_checked 2962369777 5 [2,2,2,2,3,37,1668001] (by decide +kernel)
  · exact @power_one 2962369777 5 (2962369777-1) [false,false,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2962369777)^((2962369777-1)/2) ≠ 1 :=
      @power_ne_one 2962369777 5 ((2962369777-1)/2) [false,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2962369777)^((2962369777-1)/3) ≠ 1 :=
      @power_ne_one 2962369777 5 ((2962369777-1)/3) [false,false,false,false,true,false,true,false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 2962369777)^((2962369777-1)/37) ≠ 1 :=
      @power_ne_one 2962369777 5 ((2962369777-1)/37) [false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1668001 : (5 : ZMod 2962369777)^((2962369777-1)/1668001) ≠ 1 :=
      @power_ne_one 2962369777 5 ((2962369777-1)/1668001) [false,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime37,h37,prime1668001,h1668001,True.intro⟩

theorem prime2962612571 : Nat.Prime 2962612571 := by
  apply prime_of_checked 2962612571 6 [2,5,37,47,170363] (by decide +kernel)
  · exact @power_one 2962612571 6 (2962612571-1) [false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 2962612571)^((2962612571-1)/2) ≠ 1 :=
      @power_ne_one 2962612571 6 ((2962612571-1)/2) [true,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2962612571)^((2962612571-1)/5) ≠ 1 :=
      @power_ne_one 2962612571 6 ((2962612571-1)/5) [false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 2962612571)^((2962612571-1)/37) ≠ 1 :=
      @power_ne_one 2962612571 6 ((2962612571-1)/37) [false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (6 : ZMod 2962612571)^((2962612571-1)/47) ≠ 1 :=
      @power_ne_one 2962612571 6 ((2962612571-1)/47) [false,true,true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h170363 : (6 : ZMod 2962612571)^((2962612571-1)/170363) ≠ 1 :=
      @power_ne_one 2962612571 6 ((2962612571-1)/170363) [false,true,true,true,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime37,h37,prime47,h47,prime170363,h170363,True.intro⟩

theorem prime2962658939 : Nat.Prime 2962658939 := by
  apply prime_of_checked 2962658939 2 [2,83,269,66347] (by decide +kernel)
  · exact @power_one 2962658939 2 (2962658939-1) [false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2962658939)^((2962658939-1)/2) ≠ 1 :=
      @power_ne_one 2962658939 2 ((2962658939-1)/2) [true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 2962658939)^((2962658939-1)/83) ≠ 1 :=
      @power_ne_one 2962658939 2 ((2962658939-1)/83) [false,true,true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (2 : ZMod 2962658939)^((2962658939-1)/269) ≠ 1 :=
      @power_ne_one 2962658939 2 ((2962658939-1)/269) [false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h66347 : (2 : ZMod 2962658939)^((2962658939-1)/66347) ≠ 1 :=
      @power_ne_one 2962658939 2 ((2962658939-1)/66347) [false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime83,h83,prime269,h269,prime66347,h66347,True.intro⟩

theorem prime2962669877 : Nat.Prime 2962669877 := by
  apply prime_of_checked 2962669877 2 [2,2,31,241,99139] (by decide +kernel)
  · exact @power_one 2962669877 2 (2962669877-1) [false,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2962669877)^((2962669877-1)/2) ≠ 1 :=
      @power_ne_one 2962669877 2 ((2962669877-1)/2) [false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2962669877)^((2962669877-1)/31) ≠ 1 :=
      @power_ne_one 2962669877 2 ((2962669877-1)/31) [false,false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 2962669877)^((2962669877-1)/241) ≠ 1 :=
      @power_ne_one 2962669877 2 ((2962669877-1)/241) [false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h99139 : (2 : ZMod 2962669877)^((2962669877-1)/99139) ≠ 1 :=
      @power_ne_one 2962669877 2 ((2962669877-1)/99139) [false,false,true,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime31,h31,prime241,h241,prime99139,h99139,True.intro⟩

theorem prime2962669901 : Nat.Prime 2962669901 := by
  apply prime_of_checked 2962669901 3 [2,2,5,5,17,43,40529] (by decide +kernel)
  · exact @power_one 2962669901 3 (2962669901-1) [false,false,true,true,false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2962669901)^((2962669901-1)/2) ≠ 1 :=
      @power_ne_one 2962669901 3 ((2962669901-1)/2) [false,true,true,false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2962669901)^((2962669901-1)/5) ≠ 1 :=
      @power_ne_one 2962669901 3 ((2962669901-1)/5) [false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2962669901)^((2962669901-1)/17) ≠ 1 :=
      @power_ne_one 2962669901 3 ((2962669901-1)/17) [false,false,true,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 2962669901)^((2962669901-1)/43) ≠ 1 :=
      @power_ne_one 2962669901 3 ((2962669901-1)/43) [false,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h40529 : (3 : ZMod 2962669901)^((2962669901-1)/40529) ≠ 1 :=
      @power_ne_one 2962669901 3 ((2962669901-1)/40529) [false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime17,h17,prime43,h43,prime40529,h40529,True.intro⟩

theorem prime2962680823 : Nat.Prime 2962680823 := by
  apply prime_of_checked 2962680823 3 [2,3,3,43,109,35117] (by decide +kernel)
  · exact @power_one 2962680823 3 (2962680823-1) [false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2962680823)^((2962680823-1)/2) ≠ 1 :=
      @power_ne_one 2962680823 3 ((2962680823-1)/2) [true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2962680823)^((2962680823-1)/3) ≠ 1 :=
      @power_ne_one 2962680823 3 ((2962680823-1)/3) [false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 2962680823)^((2962680823-1)/43) ≠ 1 :=
      @power_ne_one 2962680823 3 ((2962680823-1)/43) [false,true,false,false,false,true,true,true,false,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 2962680823)^((2962680823-1)/109) ≠ 1 :=
      @power_ne_one 2962680823 3 ((2962680823-1)/109) [false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h35117 : (3 : ZMod 2962680823)^((2962680823-1)/35117) ≠ 1 :=
      @power_ne_one 2962680823 3 ((2962680823-1)/35117) [false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime43,h43,prime109,h109,prime35117,h35117,True.intro⟩

theorem prime2962683431 : Nat.Prime 2962683431 := by
  apply prime_of_checked 2962683431 7 [2,5,7,42324049] (by decide +kernel)
  · exact @power_one 2962683431 7 (2962683431-1) [false,true,true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2962683431)^((2962683431-1)/2) ≠ 1 :=
      @power_ne_one 2962683431 7 ((2962683431-1)/2) [true,true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2962683431)^((2962683431-1)/5) ≠ 1 :=
      @power_ne_one 2962683431 7 ((2962683431-1)/5) [false,true,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 2962683431)^((2962683431-1)/7) ≠ 1 :=
      @power_ne_one 2962683431 7 ((2962683431-1)/7) [false,true,false,true,false,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h42324049 : (7 : ZMod 2962683431)^((2962683431-1)/42324049) ≠ 1 :=
      @power_ne_one 2962683431 7 ((2962683431-1)/42324049) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime42324049,h42324049,True.intro⟩

theorem prime3269690077 : Nat.Prime 3269690077 := by
  apply prime_of_checked 3269690077 5 [2,2,3,272474173] (by decide +kernel)
  · exact @power_one 3269690077 5 (3269690077-1) [false,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3269690077)^((3269690077-1)/2) ≠ 1 :=
      @power_ne_one 3269690077 5 ((3269690077-1)/2) [false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3269690077)^((3269690077-1)/3) ≠ 1 :=
      @power_ne_one 3269690077 5 ((3269690077-1)/3) [false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h272474173 : (5 : ZMod 3269690077)^((3269690077-1)/272474173) ≠ 1 :=
      @power_ne_one 3269690077 5 ((3269690077-1)/272474173) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime272474173,h272474173,True.intro⟩

theorem prime3276346397 : Nat.Prime 3276346397 := by
  apply prime_of_checked 3276346397 2 [2,2,19,43109821] (by decide +kernel)
  · exact @power_one 3276346397 2 (3276346397-1) [false,false,true,true,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3276346397)^((3276346397-1)/2) ≠ 1 :=
      @power_ne_one 3276346397 2 ((3276346397-1)/2) [false,true,true,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 3276346397)^((3276346397-1)/19) ≠ 1 :=
      @power_ne_one 3276346397 2 ((3276346397-1)/19) [false,false,true,false,true,true,true,true,false,true,true,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43109821 : (2 : ZMod 3276346397)^((3276346397-1)/43109821) ≠ 1 :=
      @power_ne_one 3276346397 2 ((3276346397-1)/43109821) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime43109821,h43109821,True.intro⟩

theorem prime3976801681 : Nat.Prime 3976801681 := by
  apply prime_of_checked 3976801681 13 [2,2,2,2,3,5,43,181,2129] (by decide +kernel)
  · exact @power_one 3976801681 13 (3976801681-1) [false,false,false,false,true,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 3976801681)^((3976801681-1)/2) ≠ 1 :=
      @power_ne_one 3976801681 13 ((3976801681-1)/2) [false,false,false,true,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 3976801681)^((3976801681-1)/3) ≠ 1 :=
      @power_ne_one 3976801681 13 ((3976801681-1)/3) [false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 3976801681)^((3976801681-1)/5) ≠ 1 :=
      @power_ne_one 3976801681 13 ((3976801681-1)/5) [false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (13 : ZMod 3976801681)^((3976801681-1)/43) ≠ 1 :=
      @power_ne_one 3976801681 13 ((3976801681-1)/43) [false,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (13 : ZMod 3976801681)^((3976801681-1)/181) ≠ 1 :=
      @power_ne_one 3976801681 13 ((3976801681-1)/181) [false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2129 : (13 : ZMod 3976801681)^((3976801681-1)/2129) ≠ 1 :=
      @power_ne_one 3976801681 13 ((3976801681-1)/2129) [false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime43,h43,prime181,h181,prime2129,h2129,True.intro⟩

theorem prime3977772817 : Nat.Prime 3977772817 := by
  apply prime_of_checked 3977772817 5 [2,2,2,2,3,19,4361593] (by decide +kernel)
  · exact @power_one 3977772817 5 (3977772817-1) [false,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3977772817)^((3977772817-1)/2) ≠ 1 :=
      @power_ne_one 3977772817 5 ((3977772817-1)/2) [false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3977772817)^((3977772817-1)/3) ≠ 1 :=
      @power_ne_one 3977772817 5 ((3977772817-1)/3) [false,false,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 3977772817)^((3977772817-1)/19) ≠ 1 :=
      @power_ne_one 3977772817 5 ((3977772817-1)/19) [false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4361593 : (5 : ZMod 3977772817)^((3977772817-1)/4361593) ≠ 1 :=
      @power_ne_one 3977772817 5 ((3977772817-1)/4361593) [false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime19,h19,prime4361593,h4361593,True.intro⟩

theorem prime3977775817 : Nat.Prime 3977775817 := by
  apply prime_of_checked 3977775817 5 [2,2,2,3,7,47,503771] (by decide +kernel)
  · exact @power_one 3977775817 5 (3977775817-1) [false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3977775817)^((3977775817-1)/2) ≠ 1 :=
      @power_ne_one 3977775817 5 ((3977775817-1)/2) [false,false,true,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3977775817)^((3977775817-1)/3) ≠ 1 :=
      @power_ne_one 3977775817 5 ((3977775817-1)/3) [false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 3977775817)^((3977775817-1)/7) ≠ 1 :=
      @power_ne_one 3977775817 5 ((3977775817-1)/7) [false,false,false,true,true,true,true,true,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 3977775817)^((3977775817-1)/47) ≠ 1 :=
      @power_ne_one 3977775817 5 ((3977775817-1)/47) [false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h503771 : (5 : ZMod 3977775817)^((3977775817-1)/503771) ≠ 1 :=
      @power_ne_one 3977775817 5 ((3977775817-1)/503771) [false,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime47,h47,prime503771,h503771,True.intro⟩

theorem prime4023541091 : Nat.Prime 4023541091 := by
  apply prime_of_checked 4023541091 2 [2,5,61,1249,5281] (by decide +kernel)
  · exact @power_one 4023541091 2 (4023541091-1) [false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4023541091)^((4023541091-1)/2) ≠ 1 :=
      @power_ne_one 4023541091 2 ((4023541091-1)/2) [true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 4023541091)^((4023541091-1)/5) ≠ 1 :=
      @power_ne_one 4023541091 2 ((4023541091-1)/5) [false,true,false,true,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 4023541091)^((4023541091-1)/61) ≠ 1 :=
      @power_ne_one 4023541091 2 ((4023541091-1)/61) [false,true,false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1249 : (2 : ZMod 4023541091)^((4023541091-1)/1249) ≠ 1 :=
      @power_ne_one 4023541091 2 ((4023541091-1)/1249) [false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5281 : (2 : ZMod 4023541091)^((4023541091-1)/5281) ≠ 1 :=
      @power_ne_one 4023541091 2 ((4023541091-1)/5281) [false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime61,h61,prime1249,h1249,prime5281,h5281,True.intro⟩

theorem prime4291455227 : Nat.Prime 4291455227 := by
  apply prime_of_checked 4291455227 2 [2,47,47,971357] (by decide +kernel)
  · exact @power_one 4291455227 2 (4291455227-1) [false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4291455227)^((4291455227-1)/2) ≠ 1 :=
      @power_ne_one 4291455227 2 ((4291455227-1)/2) [true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 4291455227)^((4291455227-1)/47) ≠ 1 :=
      @power_ne_one 4291455227 2 ((4291455227-1)/47) [false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h971357 : (2 : ZMod 4291455227)^((4291455227-1)/971357) ≠ 1 :=
      @power_ne_one 4291455227 2 ((4291455227-1)/971357) [false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime47,h47,prime47,h47,prime971357,h971357,True.intro⟩

theorem prime4291455379 : Nat.Prime 4291455379 := by
  apply prime_of_checked 4291455379 3 [2,3,7,7,809,18043] (by decide +kernel)
  · exact @power_one 4291455379 3 (4291455379-1) [false,true,false,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4291455379)^((4291455379-1)/2) ≠ 1 :=
      @power_ne_one 4291455379 3 ((4291455379-1)/2) [true,false,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4291455379)^((4291455379-1)/3) ≠ 1 :=
      @power_ne_one 4291455379 3 ((4291455379-1)/3) [false,true,true,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 4291455379)^((4291455379-1)/7) ≠ 1 :=
      @power_ne_one 4291455379 3 ((4291455379-1)/7) [false,true,true,true,true,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h809 : (3 : ZMod 4291455379)^((4291455379-1)/809) ≠ 1 :=
      @power_ne_one 4291455379 3 ((4291455379-1)/809) [false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h18043 : (3 : ZMod 4291455379)^((4291455379-1)/18043) ≠ 1 :=
      @power_ne_one 4291455379 3 ((4291455379-1)/18043) [false,true,true,false,true,false,false,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime809,h809,prime18043,h18043,True.intro⟩

theorem prime4531085203 : Nat.Prime 4531085203 := by
  apply prime_of_checked 4531085203 2 [2,3,7,2621,41161] (by decide +kernel)
  · exact @power_one 4531085203 2 (4531085203-1) [false,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4531085203)^((4531085203-1)/2) ≠ 1 :=
      @power_ne_one 4531085203 2 ((4531085203-1)/2) [true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4531085203)^((4531085203-1)/3) ≠ 1 :=
      @power_ne_one 4531085203 2 ((4531085203-1)/3) [false,true,true,false,false,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 4531085203)^((4531085203-1)/7) ≠ 1 :=
      @power_ne_one 4531085203 2 ((4531085203-1)/7) [false,true,true,true,true,false,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2621 : (2 : ZMod 4531085203)^((4531085203-1)/2621) ≠ 1 :=
      @power_ne_one 4531085203 2 ((4531085203-1)/2621) [false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41161 : (2 : ZMod 4531085203)^((4531085203-1)/41161) ≠ 1 :=
      @power_ne_one 4531085203 2 ((4531085203-1)/41161) [false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime2621,h2621,prime41161,h41161,True.intro⟩

theorem prime4679163847 : Nat.Prime 4679163847 := by
  apply prime_of_checked 4679163847 7 [2,3,3,7,2879,12899] (by decide +kernel)
  · exact @power_one 4679163847 7 (4679163847-1) [false,true,true,false,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4679163847)^((4679163847-1)/2) ≠ 1 :=
      @power_ne_one 4679163847 7 ((4679163847-1)/2) [true,true,false,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 4679163847)^((4679163847-1)/3) ≠ 1 :=
      @power_ne_one 4679163847 7 ((4679163847-1)/3) [false,true,false,false,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 4679163847)^((4679163847-1)/7) ≠ 1 :=
      @power_ne_one 4679163847 7 ((4679163847-1)/7) [false,true,false,true,false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2879 : (7 : ZMod 4679163847)^((4679163847-1)/2879) ≠ 1 :=
      @power_ne_one 4679163847 7 ((4679163847-1)/2879) [false,true,false,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12899 : (7 : ZMod 4679163847)^((4679163847-1)/12899) ≠ 1 :=
      @power_ne_one 4679163847 7 ((4679163847-1)/12899) [false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime2879,h2879,prime12899,h12899,True.intro⟩

theorem prime4795474913 : Nat.Prime 4795474913 := by
  apply prime_of_checked 4795474913 3 [2,2,2,2,2,151,992441] (by decide +kernel)
  · exact @power_one 4795474913 3 (4795474913-1) [false,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4795474913)^((4795474913-1)/2) ≠ 1 :=
      @power_ne_one 4795474913 3 ((4795474913-1)/2) [false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 4795474913)^((4795474913-1)/151) ≠ 1 :=
      @power_ne_one 4795474913 3 ((4795474913-1)/151) [false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h992441 : (3 : ZMod 4795474913)^((4795474913-1)/992441) ≠ 1 :=
      @power_ne_one 4795474913 3 ((4795474913-1)/992441) [false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime151,h151,prime992441,h992441,True.intro⟩

theorem prime4795474921 : Nat.Prime 4795474921 := by
  apply prime_of_checked 4795474921 11 [2,2,2,3,5,17,2350723] (by decide +kernel)
  · exact @power_one 4795474921 11 (4795474921-1) [false,false,false,true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 4795474921)^((4795474921-1)/2) ≠ 1 :=
      @power_ne_one 4795474921 11 ((4795474921-1)/2) [false,false,true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 4795474921)^((4795474921-1)/3) ≠ 1 :=
      @power_ne_one 4795474921 11 ((4795474921-1)/3) [false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 4795474921)^((4795474921-1)/5) ≠ 1 :=
      @power_ne_one 4795474921 11 ((4795474921-1)/5) [false,false,false,true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (11 : ZMod 4795474921)^((4795474921-1)/17) ≠ 1 :=
      @power_ne_one 4795474921 11 ((4795474921-1)/17) [false,false,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2350723 : (11 : ZMod 4795474921)^((4795474921-1)/2350723) ≠ 1 :=
      @power_ne_one 4795474921 11 ((4795474921-1)/2350723) [false,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime17,h17,prime2350723,h2350723,True.intro⟩

theorem prime4798996931 : Nat.Prime 4798996931 := by
  apply prime_of_checked 4798996931 2 [2,5,7,13,701,7523] (by decide +kernel)
  · exact @power_one 4798996931 2 (4798996931-1) [false,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4798996931)^((4798996931-1)/2) ≠ 1 :=
      @power_ne_one 4798996931 2 ((4798996931-1)/2) [true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 4798996931)^((4798996931-1)/5) ≠ 1 :=
      @power_ne_one 4798996931 2 ((4798996931-1)/5) [false,true,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 4798996931)^((4798996931-1)/7) ≠ 1 :=
      @power_ne_one 4798996931 2 ((4798996931-1)/7) [false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 4798996931)^((4798996931-1)/13) ≠ 1 :=
      @power_ne_one 4798996931 2 ((4798996931-1)/13) [false,true,false,true,false,false,true,false,false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h701 : (2 : ZMod 4798996931)^((4798996931-1)/701) ≠ 1 :=
      @power_ne_one 4798996931 2 ((4798996931-1)/701) [false,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7523 : (2 : ZMod 4798996931)^((4798996931-1)/7523) ≠ 1 :=
      @power_ne_one 4798996931 2 ((4798996931-1)/7523) [false,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime13,h13,prime701,h701,prime7523,h7523,True.intro⟩

theorem prime4798999481 : Nat.Prime 4798999481 := by
  apply prime_of_checked 4798999481 3 [2,2,2,5,11,19,53,10831] (by decide +kernel)
  · exact @power_one 4798999481 3 (4798999481-1) [false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4798999481)^((4798999481-1)/2) ≠ 1 :=
      @power_ne_one 4798999481 3 ((4798999481-1)/2) [false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 4798999481)^((4798999481-1)/5) ≠ 1 :=
      @power_ne_one 4798999481 3 ((4798999481-1)/5) [false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 4798999481)^((4798999481-1)/11) ≠ 1 :=
      @power_ne_one 4798999481 3 ((4798999481-1)/11) [false,false,false,true,false,true,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 4798999481)^((4798999481-1)/19) ≠ 1 :=
      @power_ne_one 4798999481 3 ((4798999481-1)/19) [false,false,false,true,false,true,true,false,false,false,true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 4798999481)^((4798999481-1)/53) ≠ 1 :=
      @power_ne_one 4798999481 3 ((4798999481-1)/53) [false,false,false,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10831 : (3 : ZMod 4798999481)^((4798999481-1)/10831) ≠ 1 :=
      @power_ne_one 4798999481 3 ((4798999481-1)/10831) [false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime19,h19,prime53,h53,prime10831,h10831,True.intro⟩

theorem prime4844710427 : Nat.Prime 4844710427 := by
  apply prime_of_checked 4844710427 2 [2,2422355213] (by decide +kernel)
  · exact @power_one 4844710427 2 (4844710427-1) [false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4844710427)^((4844710427-1)/2) ≠ 1 :=
      @power_ne_one 4844710427 2 ((4844710427-1)/2) [true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2422355213 : (2 : ZMod 4844710427)^((4844710427-1)/2422355213) ≠ 1 :=
      @power_ne_one 4844710427 2 ((4844710427-1)/2422355213) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2422355213,h2422355213,True.intro⟩

theorem prime4844756803 : Nat.Prime 4844756803 := by
  apply prime_of_checked 4844756803 3 [2,3,113,643,11113] (by decide +kernel)
  · exact @power_one 4844756803 3 (4844756803-1) [false,true,false,false,false,false,true,false,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4844756803)^((4844756803-1)/2) ≠ 1 :=
      @power_ne_one 4844756803 3 ((4844756803-1)/2) [true,false,false,false,false,true,false,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4844756803)^((4844756803-1)/3) ≠ 1 :=
      @power_ne_one 4844756803 3 ((4844756803-1)/3) [false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (3 : ZMod 4844756803)^((4844756803-1)/113) ≠ 1 :=
      @power_ne_one 4844756803 3 ((4844756803-1)/113) [false,true,false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h643 : (3 : ZMod 4844756803)^((4844756803-1)/643) ≠ 1 :=
      @power_ne_one 4844756803 3 ((4844756803-1)/643) [false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11113 : (3 : ZMod 4844756803)^((4844756803-1)/11113) ≠ 1 :=
      @power_ne_one 4844756803 3 ((4844756803-1)/11113) [false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime113,h113,prime643,h643,prime11113,h11113,True.intro⟩

theorem prime4844764699 : Nat.Prime 4844764699 := by
  apply prime_of_checked 4844764699 2 [2,3,239,3378497] (by decide +kernel)
  · exact @power_one 4844764699 2 (4844764699-1) [false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4844764699)^((4844764699-1)/2) ≠ 1 :=
      @power_ne_one 4844764699 2 ((4844764699-1)/2) [true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4844764699)^((4844764699-1)/3) ≠ 1 :=
      @power_ne_one 4844764699 2 ((4844764699-1)/3) [false,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 4844764699)^((4844764699-1)/239) ≠ 1 :=
      @power_ne_one 4844764699 2 ((4844764699-1)/239) [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3378497 : (2 : ZMod 4844764699)^((4844764699-1)/3378497) ≠ 1 :=
      @power_ne_one 4844764699 2 ((4844764699-1)/3378497) [false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime239,h239,prime3378497,h3378497,True.intro⟩

theorem prime4844764739 : Nat.Prime 4844764739 := by
  apply prime_of_checked 4844764739 2 [2,11,11,353,56713] (by decide +kernel)
  · exact @power_one 4844764739 2 (4844764739-1) [false,true,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4844764739)^((4844764739-1)/2) ≠ 1 :=
      @power_ne_one 4844764739 2 ((4844764739-1)/2) [true,false,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 4844764739)^((4844764739-1)/11) ≠ 1 :=
      @power_ne_one 4844764739 2 ((4844764739-1)/11) [false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h353 : (2 : ZMod 4844764739)^((4844764739-1)/353) ≠ 1 :=
      @power_ne_one 4844764739 2 ((4844764739-1)/353) [false,true,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h56713 : (2 : ZMod 4844764739)^((4844764739-1)/56713) ≠ 1 :=
      @power_ne_one 4844764739 2 ((4844764739-1)/56713) [false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime11,h11,prime353,h353,prime56713,h56713,True.intro⟩

theorem prime4890529949 : Nat.Prime 4890529949 := by
  apply prime_of_checked 4890529949 2 [2,2,2287,534601] (by decide +kernel)
  · exact @power_one 4890529949 2 (4890529949-1) [false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4890529949)^((4890529949-1)/2) ≠ 1 :=
      @power_ne_one 4890529949 2 ((4890529949-1)/2) [false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2287 : (2 : ZMod 4890529949)^((4890529949-1)/2287) ≠ 1 :=
      @power_ne_one 4890529949 2 ((4890529949-1)/2287) [false,false,true,false,false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h534601 : (2 : ZMod 4890529949)^((4890529949-1)/534601) ≠ 1 :=
      @power_ne_one 4890529949 2 ((4890529949-1)/534601) [false,false,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2287,h2287,prime534601,h534601,True.intro⟩

theorem prime4953775951 : Nat.Prime 4953775951 := by
  apply prime_of_checked 4953775951 6 [2,3,3,5,5,19,263,2203] (by decide +kernel)
  · exact @power_one 4953775951 6 (4953775951-1) [false,true,true,true,false,false,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 4953775951)^((4953775951-1)/2) ≠ 1 :=
      @power_ne_one 4953775951 6 ((4953775951-1)/2) [true,true,true,false,false,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 4953775951)^((4953775951-1)/3) ≠ 1 :=
      @power_ne_one 4953775951 6 ((4953775951-1)/3) [false,true,false,true,true,false,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 4953775951)^((4953775951-1)/5) ≠ 1 :=
      @power_ne_one 4953775951 6 ((4953775951-1)/5) [false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 4953775951)^((4953775951-1)/19) ≠ 1 :=
      @power_ne_one 4953775951 6 ((4953775951-1)/19) [false,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (6 : ZMod 4953775951)^((4953775951-1)/263) ≠ 1 :=
      @power_ne_one 4953775951 6 ((4953775951-1)/263) [false,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2203 : (6 : ZMod 4953775951)^((4953775951-1)/2203) ≠ 1 :=
      @power_ne_one 4953775951 6 ((4953775951-1)/2203) [false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime19,h19,prime263,h263,prime2203,h2203,True.intro⟩

theorem prime4987161209 : Nat.Prime 4987161209 := by
  apply prime_of_checked 4987161209 3 [2,2,2,17,23,31,51431] (by decide +kernel)
  · exact @power_one 4987161209 3 (4987161209-1) [false,false,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4987161209)^((4987161209-1)/2) ≠ 1 :=
      @power_ne_one 4987161209 3 ((4987161209-1)/2) [false,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 4987161209)^((4987161209-1)/17) ≠ 1 :=
      @power_ne_one 4987161209 3 ((4987161209-1)/17) [false,false,false,true,true,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 4987161209)^((4987161209-1)/23) ≠ 1 :=
      @power_ne_one 4987161209 3 ((4987161209-1)/23) [false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 4987161209)^((4987161209-1)/31) ≠ 1 :=
      @power_ne_one 4987161209 3 ((4987161209-1)/31) [false,false,false,true,false,false,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h51431 : (3 : ZMod 4987161209)^((4987161209-1)/51431) ≠ 1 :=
      @power_ne_one 4987161209 3 ((4987161209-1)/51431) [false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime23,h23,prime31,h31,prime51431,h51431,True.intro⟩

theorem prime4992349867 : Nat.Prime 4992349867 := by
  apply prime_of_checked 4992349867 5 [2,3,7,118865473] (by decide +kernel)
  · exact @power_one 4992349867 5 (4992349867-1) [false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4992349867)^((4992349867-1)/2) ≠ 1 :=
      @power_ne_one 4992349867 5 ((4992349867-1)/2) [true,false,true,false,true,false,true,false,true,true,false,true,true,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4992349867)^((4992349867-1)/3) ≠ 1 :=
      @power_ne_one 4992349867 5 ((4992349867-1)/3) [false,true,true,true,false,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 4992349867)^((4992349867-1)/7) ≠ 1 :=
      @power_ne_one 4992349867 5 ((4992349867-1)/7) [false,true,true,false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h118865473 : (5 : ZMod 4992349867)^((4992349867-1)/118865473) ≠ 1 :=
      @power_ne_one 4992349867 5 ((4992349867-1)/118865473) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime118865473,h118865473,True.intro⟩

theorem prime4992835439 : Nat.Prime 4992835439 := by
  apply prime_of_checked 4992835439 7 [2,73,34197503] (by decide +kernel)
  · exact @power_one 4992835439 7 (4992835439-1) [false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4992835439)^((4992835439-1)/2) ≠ 1 :=
      @power_ne_one 4992835439 7 ((4992835439-1)/2) [true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (7 : ZMod 4992835439)^((4992835439-1)/73) ≠ 1 :=
      @power_ne_one 4992835439 7 ((4992835439-1)/73) [false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h34197503 : (7 : ZMod 4992835439)^((4992835439-1)/34197503) ≠ 1 :=
      @power_ne_one 4992835439 7 ((4992835439-1)/34197503) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime73,h73,prime34197503,h34197503,True.intro⟩

theorem prime4992846409 : Nat.Prime 4992846409 := by
  apply prime_of_checked 4992846409 7 [2,2,2,3,3,11,83,151,503] (by decide +kernel)
  · exact @power_one 4992846409 7 (4992846409-1) [false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4992846409)^((4992846409-1)/2) ≠ 1 :=
      @power_ne_one 4992846409 7 ((4992846409-1)/2) [false,false,true,false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 4992846409)^((4992846409-1)/3) ≠ 1 :=
      @power_ne_one 4992846409 7 ((4992846409-1)/3) [false,false,false,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 4992846409)^((4992846409-1)/11) ≠ 1 :=
      @power_ne_one 4992846409 7 ((4992846409-1)/11) [false,false,false,true,true,false,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (7 : ZMod 4992846409)^((4992846409-1)/83) ≠ 1 :=
      @power_ne_one 4992846409 7 ((4992846409-1)/83) [false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (7 : ZMod 4992846409)^((4992846409-1)/151) ≠ 1 :=
      @power_ne_one 4992846409 7 ((4992846409-1)/151) [false,false,false,true,true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h503 : (7 : ZMod 4992846409)^((4992846409-1)/503) ≠ 1 :=
      @power_ne_one 4992846409 7 ((4992846409-1)/503) [false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime83,h83,prime151,h151,prime503,h503,True.intro⟩

theorem prime4992864049 : Nat.Prime 4992864049 := by
  apply prime_of_checked 4992864049 7 [2,2,2,2,3,3,3413,10159] (by decide +kernel)
  · exact @power_one 4992864049 7 (4992864049-1) [false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4992864049)^((4992864049-1)/2) ≠ 1 :=
      @power_ne_one 4992864049 7 ((4992864049-1)/2) [false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 4992864049)^((4992864049-1)/3) ≠ 1 :=
      @power_ne_one 4992864049 7 ((4992864049-1)/3) [false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3413 : (7 : ZMod 4992864049)^((4992864049-1)/3413) ≠ 1 :=
      @power_ne_one 4992864049 7 ((4992864049-1)/3413) [false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10159 : (7 : ZMod 4992864049)^((4992864049-1)/10159) ≠ 1 :=
      @power_ne_one 4992864049 7 ((4992864049-1)/10159) [false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3413,h3413,prime10159,h10159,True.intro⟩

end A154258.ThreePrime71503
