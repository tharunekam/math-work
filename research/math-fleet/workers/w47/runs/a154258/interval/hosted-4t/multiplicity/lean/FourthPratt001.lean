import KernelPratt

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2 : Nat.Prime 2 := by
  decide +kernel

theorem prime_3 : Nat.Prime 3 := by
  decide +kernel

theorem prime_5 : Nat.Prime 5 := by
  decide +kernel

theorem prime_17 : Nat.Prime 17 := by
  decide +kernel

theorem prime_31 : Nat.Prime 31 := by
  decide +kernel

theorem prime_43 : Nat.Prime 43 := by
  decide +kernel

theorem prime_7 : Nat.Prime 7 := by
  decide +kernel

theorem prime_23 : Nat.Prime 23 := by
  decide +kernel

theorem prime_571 : Nat.Prime 571 := by
  decide +kernel

theorem prime_26267 : Nat.Prime 26267 := by
  apply prime_of_checked 26267 2 [2,23,571] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 26267)^((26267-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 26267)^((26267-1)/23)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h571 : (2 : ZMod 26267)^((26267-1)/571)≠1 := power_ne_one [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_571,h571,True.intro⟩

theorem prime_367739 : Nat.Prime 367739 := by
  apply prime_of_checked 367739 2 [2,7,26267] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 367739)^((367739-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 367739)^((367739-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26267 : (2 : ZMod 367739)^((367739-1)/26267)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_26267,h26267,True.intro⟩

theorem prime_2941176523 : Nat.Prime 2941176523 := by
  apply prime_of_checked 2941176523 2 [2,3,31,43,367739] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2941176523)^((2941176523-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2941176523)^((2941176523-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2941176523)^((2941176523-1)/31)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 2941176523)^((2941176523-1)/43)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h367739 : (2 : ZMod 2941176523)^((2941176523-1)/367739)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_31,h31,prime_43,h43,prime_367739,h367739,True.intro⟩

theorem prime_3000000053461 : Nat.Prime 3000000053461 := by
  apply prime_of_checked 3000000053461 6 [2,2,3,5,17,2941176523] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3000000053461)^((3000000053461-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3000000053461)^((3000000053461-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 3000000053461)^((3000000053461-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 3000000053461)^((3000000053461-1)/17)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2941176523 : (6 : ZMod 3000000053461)^((3000000053461-1)/2941176523)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_17,h17,prime_2941176523,h2941176523,True.intro⟩

theorem prime_13 : Nat.Prime 13 := by
  decide +kernel

theorem prime_601 : Nat.Prime 601 := by
  decide +kernel

theorem prime_57234433 : Nat.Prime 57234433 := by
  apply prime_of_checked 57234433 10 [2,2,2,2,2,2,2,2,2,2,3,31,601] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 57234433)^((57234433-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 57234433)^((57234433-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (10 : ZMod 57234433)^((57234433-1)/31)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h601 : (10 : ZMod 57234433)^((57234433-1)/601)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_31,h31,prime_601,h601,True.intro⟩

theorem prime_228937733 : Nat.Prime 228937733 := by
  apply prime_of_checked 228937733 2 [2,2,57234433] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 228937733)^((228937733-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h57234433 : (2 : ZMod 228937733)^((228937733-1)/57234433)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_57234433,h57234433,True.intro⟩

theorem prime_3000000053233 : Nat.Prime 3000000053233 := by
  apply prime_of_checked 3000000053233 5 [2,2,2,2,3,3,7,13,228937733] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000053233)^((3000000053233-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000000053233)^((3000000053233-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 3000000053233)^((3000000053233-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 3000000053233)^((3000000053233-1)/13)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h228937733 : (5 : ZMod 3000000053233)^((3000000053233-1)/228937733)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_13,h13,prime_228937733,h228937733,True.intro⟩

theorem prime_2243 : Nat.Prime 2243 := by
  decide +kernel

theorem prime_139067 : Nat.Prime 139067 := by
  apply prime_of_checked 139067 2 [2,31,2243] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 139067)^((139067-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 139067)^((139067-1)/31)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2243 : (2 : ZMod 139067)^((139067-1)/2243)≠1 := power_ne_one [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_2243,h2243,True.intro⟩

theorem prime_11 : Nat.Prime 11 := by
  decide +kernel

theorem prime_103 : Nat.Prime 103 := by
  decide +kernel

theorem prime_1348271 : Nat.Prime 1348271 := by
  apply prime_of_checked 1348271 7 [2,5,7,11,17,103] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 1348271)^((1348271-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1348271)^((1348271-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 1348271)^((1348271-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 1348271)^((1348271-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 1348271)^((1348271-1)/17)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (7 : ZMod 1348271)^((1348271-1)/103)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_11,h11,prime_17,h17,prime_103,h103,True.intro⟩

theorem prime_3000000050513 : Nat.Prime 3000000050513 := by
  apply prime_of_checked 3000000050513 3 [2,2,2,2,139067,1348271] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000050513)^((3000000050513-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139067 : (3 : ZMod 3000000050513)^((3000000050513-1)/139067)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1348271 : (3 : ZMod 3000000050513)^((3000000050513-1)/1348271)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_139067,h139067,prime_1348271,h1348271,True.intro⟩

theorem prime_19 : Nat.Prime 19 := by
  decide +kernel

theorem prime_29 : Nat.Prime 29 := by
  decide +kernel

theorem prime_3089 : Nat.Prime 3089 := by
  decide +kernel

theorem prime_55603 : Nat.Prime 55603 := by
  apply prime_of_checked 55603 2 [2,3,3,3089] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 55603)^((55603-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 55603)^((55603-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3089 : (2 : ZMod 55603)^((55603-1)/3089)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3089,h3089,True.intro⟩

theorem prime_12899897 : Nat.Prime 12899897 := by
  apply prime_of_checked 12899897 3 [2,2,2,29,55603] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 12899897)^((12899897-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 12899897)^((12899897-1)/29)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h55603 : (3 : ZMod 12899897)^((12899897-1)/55603)≠1 := power_ne_one [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_29,h29,prime_55603,h55603,True.intro⟩

theorem prime_6578947471 : Nat.Prime 6578947471 := by
  apply prime_of_checked 6578947471 3 [2,3,5,17,12899897] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 6578947471)^((6578947471-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 6578947471)^((6578947471-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 6578947471)^((6578947471-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 6578947471)^((6578947471-1)/17)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12899897 : (3 : ZMod 6578947471)^((6578947471-1)/12899897)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_17,h17,prime_12899897,h12899897,True.intro⟩

theorem prime_3000000046777 : Nat.Prime 3000000046777 := by
  apply prime_of_checked 3000000046777 5 [2,2,2,3,19,6578947471] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000046777)^((3000000046777-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3000000046777)^((3000000046777-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 3000000046777)^((3000000046777-1)/19)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6578947471 : (5 : ZMod 3000000046777)^((3000000046777-1)/6578947471)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_19,h19,prime_6578947471,h6578947471,True.intro⟩

theorem prime_809 : Nat.Prime 809 := by
  decide +kernel

theorem prime_929 : Nat.Prime 929 := by
  decide +kernel

theorem prime_332641 : Nat.Prime 332641 := by
  apply prime_of_checked 332641 19 [2,2,2,2,2,3,3,3,5,7,11] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 332641)^((332641-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 332641)^((332641-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 332641)^((332641-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (19 : ZMod 332641)^((332641-1)/7)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (19 : ZMod 332641)^((332641-1)/11)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_11,h11,True.intro⟩

theorem prime_3000000031213 : Nat.Prime 3000000031213 := by
  apply prime_of_checked 3000000031213 2 [2,2,3,809,929,332641] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000031213)^((3000000031213-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000000031213)^((3000000031213-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h809 : (2 : ZMod 3000000031213)^((3000000031213-1)/809)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h929 : (2 : ZMod 3000000031213)^((3000000031213-1)/929)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h332641 : (2 : ZMod 3000000031213)^((3000000031213-1)/332641)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_809,h809,prime_929,h929,prime_332641,h332641,True.intro⟩

theorem prime_41 : Nat.Prime 41 := by
  decide +kernel

theorem prime_353 : Nat.Prime 353 := by
  decide +kernel

theorem prime_719 : Nat.Prime 719 := by
  decide +kernel

theorem prime_60397 : Nat.Prime 60397 := by
  apply prime_of_checked 60397 5 [2,2,3,7,719] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 60397)^((60397-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 60397)^((60397-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 60397)^((60397-1)/7)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h719 : (5 : ZMod 60397)^((60397-1)/719)≠1 := power_ne_one [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_719,h719,True.intro⟩

theorem prime_45454540613 : Nat.Prime 45454540613 := by
  apply prime_of_checked 45454540613 2 [2,2,13,41,353,60397] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 45454540613)^((45454540613-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 45454540613)^((45454540613-1)/13)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 45454540613)^((45454540613-1)/41)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h353 : (2 : ZMod 45454540613)^((45454540613-1)/353)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h60397 : (2 : ZMod 45454540613)^((45454540613-1)/60397)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_41,h41,prime_353,h353,prime_60397,h60397,True.intro⟩

theorem prime_2999999680459 : Nat.Prime 2999999680459 := by
  apply prime_of_checked 2999999680459 2 [2,3,11,45454540613] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999999680459)^((2999999680459-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999999680459)^((2999999680459-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2999999680459)^((2999999680459-1)/11)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h45454540613 : (2 : ZMod 2999999680459)^((2999999680459-1)/45454540613)≠1 := power_ne_one [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_45454540613,h45454540613,True.intro⟩

theorem prime_1049 : Nat.Prime 1049 := by
  decide +kernel

theorem prime_1091 : Nat.Prime 1091 := by
  decide +kernel

theorem prime_1471 : Nat.Prime 1471 := by
  decide +kernel

theorem prime_2999995554799 : Nat.Prime 2999995554799 := by
  apply prime_of_checked 2999995554799 11 [2,3,3,3,3,11,1049,1091,1471] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2999995554799)^((2999995554799-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2999995554799)^((2999995554799-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 2999995554799)^((2999995554799-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1049 : (11 : ZMod 2999995554799)^((2999995554799-1)/1049)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1091 : (11 : ZMod 2999995554799)^((2999995554799-1)/1091)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1471 : (11 : ZMod 2999995554799)^((2999995554799-1)/1471)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_11,h11,prime_1049,h1049,prime_1091,h1091,prime_1471,h1471,True.intro⟩

theorem prime_101 : Nat.Prime 101 := by
  decide +kernel

theorem prime_739 : Nat.Prime 739 := by
  decide +kernel

theorem prime_113 : Nat.Prime 113 := by
  decide +kernel

theorem prime_2009593 : Nat.Prime 2009593 := by
  apply prime_of_checked 2009593 10 [2,2,2,3,3,13,19,113] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2009593)^((2009593-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2009593)^((2009593-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 2009593)^((2009593-1)/13)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (10 : ZMod 2009593)^((2009593-1)/19)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (10 : ZMod 2009593)^((2009593-1)/113)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_19,h19,prime_113,h113,True.intro⟩

theorem prime_2999880238541 : Nat.Prime 2999880238541 := by
  apply prime_of_checked 2999880238541 2 [2,2,5,101,739,2009593] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999880238541)^((2999880238541-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999880238541)^((2999880238541-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 2999880238541)^((2999880238541-1)/101)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h739 : (2 : ZMod 2999880238541)^((2999880238541-1)/739)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2009593 : (2 : ZMod 2999880238541)^((2999880238541-1)/2009593)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_101,h101,prime_739,h739,prime_2009593,h2009593,True.intro⟩

theorem prime_47 : Nat.Prime 47 := by
  decide +kernel

theorem prime_191 : Nat.Prime 191 := by
  decide +kernel

theorem prime_1167011 : Nat.Prime 1167011 := by
  apply prime_of_checked 1167011 2 [2,5,13,47,191] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1167011)^((1167011-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1167011)^((1167011-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1167011)^((1167011-1)/13)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 1167011)^((1167011-1)/47)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 1167011)^((1167011-1)/191)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_13,h13,prime_47,h47,prime_191,h191,True.intro⟩

theorem prime_2334023 : Nat.Prime 2334023 := by
  apply prime_of_checked 2334023 5 [2,1167011] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2334023)^((2334023-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1167011 : (5 : ZMod 2334023)^((2334023-1)/1167011)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1167011,h1167011,True.intro⟩

theorem prime_210062071 : Nat.Prime 210062071 := by
  apply prime_of_checked 210062071 3 [2,3,3,5,2334023] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 210062071)^((210062071-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 210062071)^((210062071-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 210062071)^((210062071-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2334023 : (3 : ZMod 210062071)^((210062071-1)/2334023)≠1 := power_ne_one [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_2334023,h2334023,True.intro⟩

end A154258.FourthWindowPrimes
