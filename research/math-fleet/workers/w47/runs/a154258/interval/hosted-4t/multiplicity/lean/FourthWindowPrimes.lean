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

theorem prime_2999686373881 : Nat.Prime 2999686373881 := by
  apply prime_of_checked 2999686373881 13 [2,2,2,3,5,7,17,210062071] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2999686373881)^((2999686373881-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2999686373881)^((2999686373881-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 2999686373881)^((2999686373881-1)/5)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 2999686373881)^((2999686373881-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 2999686373881)^((2999686373881-1)/17)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h210062071 : (13 : ZMod 2999686373881)^((2999686373881-1)/210062071)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_17,h17,prime_210062071,h210062071,True.intro⟩

theorem prime_73 : Nat.Prime 73 := by
  decide +kernel

theorem prime_271 : Nat.Prime 271 := by
  decide +kernel

theorem prime_162601 : Nat.Prime 162601 := by
  apply prime_of_checked 162601 7 [2,2,2,3,5,5,271] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 162601)^((162601-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 162601)^((162601-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 162601)^((162601-1)/5)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h271 : (7 : ZMod 162601)^((162601-1)/271)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_271,h271,True.intro⟩

theorem prime_2998163741579 : Nat.Prime 2998163741579 := by
  apply prime_of_checked 2998163741579 6 [2,17,17,19,23,73,162601] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2998163741579)^((2998163741579-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 2998163741579)^((2998163741579-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 2998163741579)^((2998163741579-1)/19)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 2998163741579)^((2998163741579-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (6 : ZMod 2998163741579)^((2998163741579-1)/73)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h162601 : (6 : ZMod 2998163741579)^((2998163741579-1)/162601)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_17,h17,prime_19,h19,prime_23,h23,prime_73,h73,prime_162601,h162601,True.intro⟩

theorem prime_239 : Nat.Prime 239 := by
  decide +kernel

theorem prime_6947 : Nat.Prime 6947 := by
  decide +kernel

theorem prime_6641333 : Nat.Prime 6641333 := by
  apply prime_of_checked 6641333 2 [2,2,239,6947] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6641333)^((6641333-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 6641333)^((6641333-1)/239)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6947 : (2 : ZMod 6641333)^((6641333-1)/6947)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_239,h239,prime_6947,h6947,True.intro⟩

theorem prime_136280153161 : Nat.Prime 136280153161 := by
  apply prime_of_checked 136280153161 35 [2,2,2,3,3,3,5,19,6641333] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (35 : ZMod 136280153161)^((136280153161-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (35 : ZMod 136280153161)^((136280153161-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (35 : ZMod 136280153161)^((136280153161-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (35 : ZMod 136280153161)^((136280153161-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6641333 : (35 : ZMod 136280153161)^((136280153161-1)/6641333)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_19,h19,prime_6641333,h6641333,True.intro⟩

theorem prime_2998163369543 : Nat.Prime 2998163369543 := by
  apply prime_of_checked 2998163369543 5 [2,11,136280153161] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2998163369543)^((2998163369543-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2998163369543)^((2998163369543-1)/11)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h136280153161 : (5 : ZMod 2998163369543)^((2998163369543-1)/136280153161)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_136280153161,h136280153161,True.intro⟩

theorem prime_1171 : Nat.Prime 1171 := by
  decide +kernel

theorem prime_7517 : Nat.Prime 7517 := by
  decide +kernel

theorem prime_68130630181 : Nat.Prime 68130630181 := by
  apply prime_of_checked 68130630181 2 [2,2,3,3,5,43,1171,7517] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 68130630181)^((68130630181-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 68130630181)^((68130630181-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 68130630181)^((68130630181-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 68130630181)^((68130630181-1)/43)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1171 : (2 : ZMod 68130630181)^((68130630181-1)/1171)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7517 : (2 : ZMod 68130630181)^((68130630181-1)/7517)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_43,h43,prime_1171,h1171,prime_7517,h7517,True.intro⟩

theorem prime_1498873863983 : Nat.Prime 1498873863983 := by
  apply prime_of_checked 1498873863983 5 [2,11,68130630181] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1498873863983)^((1498873863983-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 1498873863983)^((1498873863983-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h68130630181 : (5 : ZMod 1498873863983)^((1498873863983-1)/68130630181)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_68130630181,h68130630181,True.intro⟩

theorem prime_2997747727967 : Nat.Prime 2997747727967 := by
  apply prime_of_checked 2997747727967 5 [2,1498873863983] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2997747727967)^((2997747727967-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1498873863983 : (5 : ZMod 2997747727967)^((2997747727967-1)/1498873863983)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1498873863983,h1498873863983,True.intro⟩

theorem prime_68311 : Nat.Prime 68311 := by
  apply prime_of_checked 68311 6 [2,3,3,3,5,11,23] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 68311)^((68311-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 68311)^((68311-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 68311)^((68311-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 68311)^((68311-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 68311)^((68311-1)/23)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_11,h11,prime_23,h23,True.intro⟩

theorem prime_2732441 : Nat.Prime 2732441 := by
  apply prime_of_checked 2732441 3 [2,2,2,5,68311] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2732441)^((2732441-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2732441)^((2732441-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h68311 : (3 : ZMod 2732441)^((2732441-1)/68311)≠1 := power_ne_one [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_68311,h68311,True.intro⟩

theorem prime_2995192526561 : Nat.Prime 2995192526561 := by
  apply prime_of_checked 2995192526561 3 [2,2,2,2,2,5,13,17,31,2732441] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2995192526561)^((2995192526561-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2995192526561)^((2995192526561-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2995192526561)^((2995192526561-1)/13)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2995192526561)^((2995192526561-1)/17)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 2995192526561)^((2995192526561-1)/31)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2732441 : (3 : ZMod 2995192526561)^((2995192526561-1)/2732441)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_13,h13,prime_17,h17,prime_31,h31,prime_2732441,h2732441,True.intro⟩

theorem prime_67 : Nat.Prime 67 := by
  decide +kernel

theorem prime_75979 : Nat.Prime 75979 := by
  apply prime_of_checked 75979 2 [2,3,3,3,3,7,67] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 75979)^((75979-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 75979)^((75979-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 75979)^((75979-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 75979)^((75979-1)/67)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_67,h67,True.intro⟩

theorem prime_328511 : Nat.Prime 328511 := by
  apply prime_of_checked 328511 17 [2,5,7,13,19,19] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 328511)^((328511-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 328511)^((328511-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 328511)^((328511-1)/7)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 328511)^((328511-1)/13)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (17 : ZMod 328511)^((328511-1)/19)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_13,h13,prime_19,h19,prime_19,h19,True.intro⟩

theorem prime_2995192472281 : Nat.Prime 2995192472281 := by
  apply prime_of_checked 2995192472281 19 [2,2,2,3,5,75979,328511] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 2995192472281)^((2995192472281-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 2995192472281)^((2995192472281-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 2995192472281)^((2995192472281-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h75979 : (19 : ZMod 2995192472281)^((2995192472281-1)/75979)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h328511 : (19 : ZMod 2995192472281)^((2995192472281-1)/328511)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_75979,h75979,prime_328511,h328511,True.intro⟩

theorem prime_97 : Nat.Prime 97 := by
  decide +kernel

theorem prime_467 : Nat.Prime 467 := by
  decide +kernel

theorem prime_647263 : Nat.Prime 647263 := by
  apply prime_of_checked 647263 3 [2,3,3,7,11,467] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 647263)^((647263-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 647263)^((647263-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 647263)^((647263-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 647263)^((647263-1)/11)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h467 : (3 : ZMod 647263)^((647263-1)/467)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_11,h11,prime_467,h467,True.intro⟩

theorem prime_14239787 : Nat.Prime 14239787 := by
  apply prime_of_checked 14239787 2 [2,11,647263] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 14239787)^((14239787-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 14239787)^((14239787-1)/11)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h647263 : (2 : ZMod 14239787)^((14239787-1)/647263)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_647263,h647263,True.intro⟩

theorem prime_2961420022817 : Nat.Prime 2961420022817 := by
  apply prime_of_checked 2961420022817 3 [2,2,2,2,2,67,97,14239787] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2961420022817)^((2961420022817-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 2961420022817)^((2961420022817-1)/67)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 2961420022817)^((2961420022817-1)/97)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14239787 : (3 : ZMod 2961420022817)^((2961420022817-1)/14239787)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_67,h67,prime_97,h97,prime_14239787,h14239787,True.intro⟩

theorem prime_409 : Nat.Prime 409 := by
  decide +kernel

theorem prime_37 : Nat.Prime 37 := by
  decide +kernel

theorem prime_761 : Nat.Prime 761 := by
  decide +kernel

theorem prime_1576793 : Nat.Prime 1576793 := by
  apply prime_of_checked 1576793 3 [2,2,2,7,37,761] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1576793)^((1576793-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1576793)^((1576793-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 1576793)^((1576793-1)/37)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (3 : ZMod 1576793)^((1576793-1)/761)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_37,h37,prime_761,h761,True.intro⟩

theorem prime_3153587 : Nat.Prime 3153587 := by
  apply prime_of_checked 3153587 2 [2,1576793] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3153587)^((3153587-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1576793 : (2 : ZMod 3153587)^((3153587-1)/1576793)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1576793,h1576793,True.intro⟩

theorem prime_18057439163 : Nat.Prime 18057439163 := by
  apply prime_of_checked 18057439163 2 [2,7,409,3153587] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18057439163)^((18057439163-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 18057439163)^((18057439163-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h409 : (2 : ZMod 18057439163)^((18057439163-1)/409)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3153587 : (2 : ZMod 18057439163)^((18057439163-1)/3153587)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_409,h409,prime_3153587,h3153587,True.intro⟩

theorem prime_2961420022733 : Nat.Prime 2961420022733 := by
  apply prime_of_checked 2961420022733 2 [2,2,41,18057439163] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2961420022733)^((2961420022733-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 2961420022733)^((2961420022733-1)/41)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18057439163 : (2 : ZMod 2961420022733)^((2961420022733-1)/18057439163)≠1 := power_ne_one [false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_41,h41,prime_18057439163,h18057439163,True.intro⟩

theorem prime_211 : Nat.Prime 211 := by
  decide +kernel

theorem prime_1303 : Nat.Prime 1303 := by
  decide +kernel

theorem prime_11484643 : Nat.Prime 11484643 := by
  apply prime_of_checked 11484643 2 [2,3,13,113,1303] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11484643)^((11484643-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 11484643)^((11484643-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 11484643)^((11484643-1)/13)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 11484643)^((11484643-1)/113)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1303 : (2 : ZMod 11484643)^((11484643-1)/1303)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_113,h113,prime_1303,h1303,True.intro⟩

theorem prime_2946683762369 : Nat.Prime 2946683762369 := by
  apply prime_of_checked 2946683762369 3 [2,2,2,2,2,2,19,211,11484643] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946683762369)^((2946683762369-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 2946683762369)^((2946683762369-1)/19)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (3 : ZMod 2946683762369)^((2946683762369-1)/211)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11484643 : (3 : ZMod 2946683762369)^((2946683762369-1)/11484643)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_211,h211,prime_11484643,h11484643,True.intro⟩

theorem prime_241 : Nat.Prime 241 := by
  decide +kernel

theorem prime_6053 : Nat.Prime 6053 := by
  decide +kernel

theorem prime_12107 : Nat.Prime 12107 := by
  apply prime_of_checked 12107 2 [2,6053] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12107)^((12107-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6053 : (2 : ZMod 12107)^((12107-1)/6053)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_6053,h6053,True.intro⟩

theorem prime_72643 : Nat.Prime 72643 := by
  apply prime_of_checked 72643 2 [2,3,12107] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 72643)^((72643-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 72643)^((72643-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12107 : (2 : ZMod 72643)^((72643-1)/12107)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_12107,h12107,True.intro⟩

theorem prime_435859 : Nat.Prime 435859 := by
  apply prime_of_checked 435859 3 [2,3,72643] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 435859)^((435859-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 435859)^((435859-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h72643 : (3 : ZMod 435859)^((435859-1)/72643)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_72643,h72643,True.intro⟩

theorem prime_107142859381 : Nat.Prime 107142859381 := by
  apply prime_of_checked 107142859381 2 [2,2,3,5,17,241,435859] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 107142859381)^((107142859381-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 107142859381)^((107142859381-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 107142859381)^((107142859381-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 107142859381)^((107142859381-1)/17)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 107142859381)^((107142859381-1)/241)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h435859 : (2 : ZMod 107142859381)^((107142859381-1)/435859)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_17,h17,prime_241,h241,prime_435859,h435859,True.intro⟩

theorem prime_3000000062669 : Nat.Prime 3000000062669 := by
  apply prime_of_checked 3000000062669 3 [2,2,7,107142859381] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000062669)^((3000000062669-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 3000000062669)^((3000000062669-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107142859381 : (3 : ZMod 3000000062669)^((3000000062669-1)/107142859381)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_107142859381,h107142859381,True.intro⟩

theorem prime_4243 : Nat.Prime 4243 := by
  decide +kernel

theorem prime_218531473 : Nat.Prime 218531473 := by
  apply prime_of_checked 218531473 7 [2,2,2,2,3,29,37,4243] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 218531473)^((218531473-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 218531473)^((218531473-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 218531473)^((218531473-1)/29)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 218531473)^((218531473-1)/37)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4243 : (7 : ZMod 218531473)^((218531473-1)/4243)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_29,h29,prime_37,h37,prime_4243,h4243,True.intro⟩

theorem prime_11363636597 : Nat.Prime 11363636597 := by
  apply prime_of_checked 11363636597 2 [2,2,13,218531473] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11363636597)^((11363636597-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 11363636597)^((11363636597-1)/13)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h218531473 : (2 : ZMod 11363636597)^((11363636597-1)/218531473)≠1 := power_ne_one [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_218531473,h218531473,True.intro⟩

theorem prime_3000000061609 : Nat.Prime 3000000061609 := by
  apply prime_of_checked 3000000061609 7 [2,2,2,3,11,11363636597] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 3000000061609)^((3000000061609-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3000000061609)^((3000000061609-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 3000000061609)^((3000000061609-1)/11)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11363636597 : (7 : ZMod 3000000061609)^((3000000061609-1)/11363636597)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_11363636597,h11363636597,True.intro⟩

theorem prime_1117 : Nat.Prime 1117 := by
  decide +kernel

theorem prime_173 : Nat.Prime 173 := by
  decide +kernel

theorem prime_1429 : Nat.Prime 1429 := by
  decide +kernel

theorem prime_335720687 : Nat.Prime 335720687 := by
  apply prime_of_checked 335720687 5 [2,7,97,173,1429] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 335720687)^((335720687-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 335720687)^((335720687-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (5 : ZMod 335720687)^((335720687-1)/97)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (5 : ZMod 335720687)^((335720687-1)/173)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1429 : (5 : ZMod 335720687)^((335720687-1)/1429)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_97,h97,prime_173,h173,prime_1429,h1429,True.intro⟩

theorem prime_3000000059033 : Nat.Prime 3000000059033 := by
  apply prime_of_checked 3000000059033 3 [2,2,2,1117,335720687] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000059033)^((3000000059033-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1117 : (3 : ZMod 3000000059033)^((3000000059033-1)/1117)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h335720687 : (3 : ZMod 3000000059033)^((3000000059033-1)/335720687)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_1117,h1117,prime_335720687,h335720687,True.intro⟩

theorem prime_109 : Nat.Prime 109 := by
  decide +kernel

theorem prime_9677 : Nat.Prime 9677 := by
  decide +kernel

theorem prime_23437500461 : Nat.Prime 23437500461 := by
  apply prime_of_checked 23437500461 3 [2,2,5,11,101,109,9677] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 23437500461)^((23437500461-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 23437500461)^((23437500461-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 23437500461)^((23437500461-1)/11)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 23437500461)^((23437500461-1)/101)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 23437500461)^((23437500461-1)/109)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9677 : (3 : ZMod 23437500461)^((23437500461-1)/9677)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_101,h101,prime_109,h109,prime_9677,h9677,True.intro⟩

theorem prime_3000000059009 : Nat.Prime 3000000059009 := by
  apply prime_of_checked 3000000059009 3 [2,2,2,2,2,2,2,23437500461] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000059009)^((3000000059009-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23437500461 : (3 : ZMod 3000000059009)^((3000000059009-1)/23437500461)≠1 := power_ne_one [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_23437500461,h23437500461,True.intro⟩

theorem prime_59 : Nat.Prime 59 := by
  decide +kernel

theorem prime_192931 : Nat.Prime 192931 := by
  apply prime_of_checked 192931 3 [2,3,5,59,109] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 192931)^((192931-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 192931)^((192931-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 192931)^((192931-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 192931)^((192931-1)/59)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 192931)^((192931-1)/109)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_59,h59,prime_109,h109,True.intro⟩

theorem prime_16977929 : Nat.Prime 16977929 := by
  apply prime_of_checked 16977929 6 [2,2,2,11,192931] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 16977929)^((16977929-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 16977929)^((16977929-1)/11)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h192931 : (6 : ZMod 16977929)^((16977929-1)/192931)≠1 := power_ne_one [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_192931,h192931,True.intro⟩

theorem prime_500000009051 : Nat.Prime 500000009051 := by
  apply prime_of_checked 500000009051 2 [2,5,5,19,31,16977929] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 500000009051)^((500000009051-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 500000009051)^((500000009051-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 500000009051)^((500000009051-1)/19)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 500000009051)^((500000009051-1)/31)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16977929 : (2 : ZMod 500000009051)^((500000009051-1)/16977929)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_19,h19,prime_31,h31,prime_16977929,h16977929,True.intro⟩

theorem prime_3000000054307 : Nat.Prime 3000000054307 := by
  apply prime_of_checked 3000000054307 2 [2,3,500000009051] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000054307)^((3000000054307-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000000054307)^((3000000054307-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h500000009051 : (2 : ZMod 3000000054307)^((3000000054307-1)/500000009051)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_500000009051,h500000009051,True.intro⟩

theorem prime_89 : Nat.Prime 89 := by
  decide +kernel

theorem prime_229 : Nat.Prime 229 := by
  decide +kernel

theorem prime_131 : Nat.Prime 131 := by
  decide +kernel

theorem prime_23057 : Nat.Prime 23057 := by
  apply prime_of_checked 23057 5 [2,2,2,2,11,131] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 23057)^((23057-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 23057)^((23057-1)/11)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 23057)^((23057-1)/131)≠1 := power_ne_one [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_131,h131,True.intro⟩

theorem prime_221762227 : Nat.Prime 221762227 := by
  apply prime_of_checked 221762227 2 [2,3,7,229,23057] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 221762227)^((221762227-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 221762227)^((221762227-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 221762227)^((221762227-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 221762227)^((221762227-1)/229)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23057 : (2 : ZMod 221762227)^((221762227-1)/23057)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_229,h229,prime_23057,h23057,True.intro⟩

theorem prime_2999999406857 : Nat.Prime 2999999406857 := by
  apply prime_of_checked 2999999406857 3 [2,2,2,19,89,221762227] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999999406857)^((2999999406857-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 2999999406857)^((2999999406857-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 2999999406857)^((2999999406857-1)/89)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h221762227 : (3 : ZMod 2999999406857)^((2999999406857-1)/221762227)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_89,h89,prime_221762227,h221762227,True.intro⟩

theorem prime_181 : Nat.Prime 181 := by
  decide +kernel

theorem prime_263 : Nat.Prime 263 := by
  decide +kernel

theorem prime_267037 : Nat.Prime 267037 := by
  apply prime_of_checked 267037 2 [2,2,3,7,11,17,17] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 267037)^((267037-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 267037)^((267037-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 267037)^((267037-1)/7)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 267037)^((267037-1)/11)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 267037)^((267037-1)/17)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_11,h11,prime_17,h17,prime_17,h17,True.intro⟩

theorem prime_2999975905397 : Nat.Prime 2999975905397 := by
  apply prime_of_checked 2999975905397 2 [2,2,59,181,263,267037] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999975905397)^((2999975905397-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2999975905397)^((2999975905397-1)/59)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (2 : ZMod 2999975905397)^((2999975905397-1)/181)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (2 : ZMod 2999975905397)^((2999975905397-1)/263)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h267037 : (2 : ZMod 2999975905397)^((2999975905397-1)/267037)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_59,h59,prime_181,h181,prime_263,h263,prime_267037,h267037,True.intro⟩

theorem prime_95107 : Nat.Prime 95107 := by
  apply prime_of_checked 95107 5 [2,3,11,11,131] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 95107)^((95107-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 95107)^((95107-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 95107)^((95107-1)/11)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 95107)^((95107-1)/131)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_11,h11,prime_131,h131,True.intro⟩

theorem prime_16427 : Nat.Prime 16427 := by
  apply prime_of_checked 16427 2 [2,43,191] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 16427)^((16427-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 16427)^((16427-1)/43)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 16427)^((16427-1)/191)≠1 := power_ne_one [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_191,h191,True.intro⟩

theorem prime_1314161 : Nat.Prime 1314161 := by
  apply prime_of_checked 1314161 3 [2,2,2,2,5,16427] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1314161)^((1314161-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1314161)^((1314161-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16427 : (3 : ZMod 1314161)^((1314161-1)/16427)≠1 := power_ne_one [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_16427,h16427,True.intro⟩

theorem prime_7884967 : Nat.Prime 7884967 := by
  apply prime_of_checked 7884967 5 [2,3,1314161] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 7884967)^((7884967-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 7884967)^((7884967-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1314161 : (5 : ZMod 7884967)^((7884967-1)/1314161)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1314161,h1314161,True.intro⟩

theorem prime_2999662225877 : Nat.Prime 2999662225877 := by
  apply prime_of_checked 2999662225877 2 [2,2,95107,7884967] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999662225877)^((2999662225877-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h95107 : (2 : ZMod 2999662225877)^((2999662225877-1)/95107)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7884967 : (2 : ZMod 2999662225877)^((2999662225877-1)/7884967)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_95107,h95107,prime_7884967,h7884967,True.intro⟩

theorem prime_12277 : Nat.Prime 12277 := by
  apply prime_of_checked 12277 2 [2,2,3,3,11,31] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12277)^((12277-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12277)^((12277-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 12277)^((12277-1)/11)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 12277)^((12277-1)/31)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_31,h31,True.intro⟩

theorem prime_56547863 : Nat.Prime 56547863 := by
  apply prime_of_checked 56547863 5 [2,7,7,47,12277] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 56547863)^((56547863-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 56547863)^((56547863-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 56547863)^((56547863-1)/47)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12277 : (5 : ZMod 56547863)^((56547863-1)/12277)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_47,h47,prime_12277,h12277,True.intro⟩

theorem prime_5767882027 : Nat.Prime 5767882027 := by
  apply prime_of_checked 5767882027 3 [2,3,17,56547863] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 5767882027)^((5767882027-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5767882027)^((5767882027-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 5767882027)^((5767882027-1)/17)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h56547863 : (3 : ZMod 5767882027)^((5767882027-1)/56547863)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_56547863,h56547863,True.intro⟩

theorem prime_2999298654041 : Nat.Prime 2999298654041 := by
  apply prime_of_checked 2999298654041 3 [2,2,2,5,13,5767882027] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999298654041)^((2999298654041-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2999298654041)^((2999298654041-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2999298654041)^((2999298654041-1)/13)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5767882027 : (3 : ZMod 2999298654041)^((2999298654041-1)/5767882027)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_13,h13,prime_5767882027,h5767882027,True.intro⟩

theorem prime_967 : Nat.Prime 967 := by
  decide +kernel

theorem prime_277 : Nat.Prime 277 := by
  decide +kernel

theorem prime_6200923 : Nat.Prime 6200923 := by
  apply prime_of_checked 6200923 5 [2,3,7,13,41,277] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 6200923)^((6200923-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 6200923)^((6200923-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 6200923)^((6200923-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 6200923)^((6200923-1)/13)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 6200923)^((6200923-1)/41)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (5 : ZMod 6200923)^((6200923-1)/277)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_41,h41,prime_277,h277,True.intro⟩

theorem prime_59962925411 : Nat.Prime 59962925411 := by
  apply prime_of_checked 59962925411 2 [2,5,967,6200923] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 59962925411)^((59962925411-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 59962925411)^((59962925411-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h967 : (2 : ZMod 59962925411)^((59962925411-1)/967)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6200923 : (2 : ZMod 59962925411)^((59962925411-1)/6200923)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_967,h967,prime_6200923,h6200923,True.intro⟩

theorem prime_2998146270551 : Nat.Prime 2998146270551 := by
  apply prime_of_checked 2998146270551 11 [2,5,5,59962925411] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2998146270551)^((2998146270551-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 2998146270551)^((2998146270551-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59962925411 : (11 : ZMod 2998146270551)^((2998146270551-1)/59962925411)≠1 := power_ne_one [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_59962925411,h59962925411,True.intro⟩

theorem prime_6427 : Nat.Prime 6427 := by
  decide +kernel

theorem prime_19993 : Nat.Prime 19993 := by
  apply prime_of_checked 19993 10 [2,2,2,3,7,7,17] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 19993)^((19993-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 19993)^((19993-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 19993)^((19993-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 19993)^((19993-1)/17)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_17,h17,True.intro⟩

theorem prime_79973 : Nat.Prime 79973 := by
  apply prime_of_checked 79973 2 [2,2,19993] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 79973)^((79973-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19993 : (2 : ZMod 79973)^((79973-1)/19993)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19993,h19993,True.intro⟩

theorem prime_479839 : Nat.Prime 479839 := by
  apply prime_of_checked 479839 6 [2,3,79973] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 479839)^((479839-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 479839)^((479839-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79973 : (6 : ZMod 479839)^((479839-1)/79973)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_79973,h79973,True.intro⟩

theorem prime_67846355567 : Nat.Prime 67846355567 := by
  apply prime_of_checked 67846355567 5 [2,11,6427,479839] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 67846355567)^((67846355567-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 67846355567)^((67846355567-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6427 : (5 : ZMod 67846355567)^((67846355567-1)/6427)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h479839 : (5 : ZMod 67846355567)^((67846355567-1)/479839)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_6427,h6427,prime_479839,h479839,True.intro⟩

theorem prime_2985239644949 : Nat.Prime 2985239644949 := by
  apply prime_of_checked 2985239644949 2 [2,2,11,67846355567] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2985239644949)^((2985239644949-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2985239644949)^((2985239644949-1)/11)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67846355567 : (2 : ZMod 2985239644949)^((2985239644949-1)/67846355567)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_67846355567,h67846355567,True.intro⟩

theorem prime_197 : Nat.Prime 197 := by
  decide +kernel

theorem prime_563 : Nat.Prime 563 := by
  decide +kernel

theorem prime_9094703 : Nat.Prime 9094703 := by
  apply prime_of_checked 9094703 5 [2,41,197,563] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 9094703)^((9094703-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 9094703)^((9094703-1)/41)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (5 : ZMod 9094703)^((9094703-1)/197)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (5 : ZMod 9094703)^((9094703-1)/563)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_41,h41,prime_197,h197,prime_563,h563,True.intro⟩

theorem prime_184167735751 : Nat.Prime 184167735751 := by
  apply prime_of_checked 184167735751 3 [2,3,3,3,3,5,5,5,9094703] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 184167735751)^((184167735751-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 184167735751)^((184167735751-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 184167735751)^((184167735751-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9094703 : (3 : ZMod 184167735751)^((184167735751-1)/9094703)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_5,h5,prime_9094703,h9094703,True.intro⟩

theorem prime_2946683772017 : Nat.Prime 2946683772017 := by
  apply prime_of_checked 2946683772017 3 [2,2,2,2,184167735751] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946683772017)^((2946683772017-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h184167735751 : (3 : ZMod 2946683772017)^((2946683772017-1)/184167735751)≠1 := power_ne_one [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_184167735751,h184167735751,True.intro⟩

theorem prime_179 : Nat.Prime 179 := by
  decide +kernel

theorem prime_1741 : Nat.Prime 1741 := by
  decide +kernel

theorem prime_623279 : Nat.Prime 623279 := by
  apply prime_of_checked 623279 13 [2,179,1741] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 623279)^((623279-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (13 : ZMod 623279)^((623279-1)/179)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1741 : (13 : ZMod 623279)^((623279-1)/1741)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_179,h179,prime_1741,h1741,True.intro⟩

theorem prime_138367939 : Nat.Prime 138367939 := by
  apply prime_of_checked 138367939 2 [2,3,37,623279] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 138367939)^((138367939-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 138367939)^((138367939-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 138367939)^((138367939-1)/37)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h623279 : (2 : ZMod 138367939)^((138367939-1)/623279)≠1 := power_ne_one [false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_37,h37,prime_623279,h623279,True.intro⟩

theorem prime_3044094659 : Nat.Prime 3044094659 := by
  apply prime_of_checked 3044094659 2 [2,11,138367939] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3044094659)^((3044094659-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3044094659)^((3044094659-1)/11)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h138367939 : (2 : ZMod 3044094659)^((3044094659-1)/138367939)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_138367939,h138367939,True.intro⟩

theorem prime_2946683629913 : Nat.Prime 2946683629913 := by
  apply prime_of_checked 2946683629913 3 [2,2,2,11,11,3044094659] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946683629913)^((2946683629913-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 2946683629913)^((2946683629913-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3044094659 : (3 : ZMod 2946683629913)^((2946683629913-1)/3044094659)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_11,h11,prime_3044094659,h3044094659,True.intro⟩

theorem prime_1367 : Nat.Prime 1367 := by
  decide +kernel

theorem prime_4489549 : Nat.Prime 4489549 := by
  apply prime_of_checked 4489549 2 [2,2,3,7,19,29,97] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 4489549)^((4489549-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4489549)^((4489549-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 4489549)^((4489549-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 4489549)^((4489549-1)/19)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 4489549)^((4489549-1)/29)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 4489549)^((4489549-1)/97)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_19,h19,prime_29,h29,prime_97,h97,True.intro⟩

theorem prime_44895491 : Nat.Prime 44895491 := by
  apply prime_of_checked 44895491 2 [2,5,4489549] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 44895491)^((44895491-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 44895491)^((44895491-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4489549 : (2 : ZMod 44895491)^((44895491-1)/4489549)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_4489549,h4489549,True.intro⟩

theorem prime_269372947 : Nat.Prime 269372947 := by
  apply prime_of_checked 269372947 2 [2,3,44895491] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 269372947)^((269372947-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 269372947)^((269372947-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h44895491 : (2 : ZMod 269372947)^((269372947-1)/44895491)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_44895491,h44895491,True.intro⟩

theorem prime_2945862548393 : Nat.Prime 2945862548393 := by
  apply prime_of_checked 2945862548393 3 [2,2,2,1367,269372947] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2945862548393)^((2945862548393-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1367 : (3 : ZMod 2945862548393)^((2945862548393-1)/1367)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269372947 : (3 : ZMod 2945862548393)^((2945862548393-1)/269372947)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_1367,h1367,prime_269372947,h269372947,True.intro⟩

theorem prime_98057 : Nat.Prime 98057 := by
  apply prime_of_checked 98057 3 [2,2,2,7,17,103] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 98057)^((98057-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 98057)^((98057-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 98057)^((98057-1)/17)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (3 : ZMod 98057)^((98057-1)/103)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_17,h17,prime_103,h103,True.intro⟩

theorem prime_8111 : Nat.Prime 8111 := by
  decide +kernel

theorem prime_1768199 : Nat.Prime 1768199 := by
  apply prime_of_checked 1768199 11 [2,109,8111] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1768199)^((1768199-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (11 : ZMod 1768199)^((1768199-1)/109)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8111 : (11 : ZMod 1768199)^((1768199-1)/8111)≠1 := power_ne_one [false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_109,h109,prime_8111,h8111,True.intro⟩

theorem prime_2774148629489 : Nat.Prime 2774148629489 := by
  apply prime_of_checked 2774148629489 3 [2,2,2,2,98057,1768199] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2774148629489)^((2774148629489-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h98057 : (3 : ZMod 2774148629489)^((2774148629489-1)/98057)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1768199 : (3 : ZMod 2774148629489)^((2774148629489-1)/1768199)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_98057,h98057,prime_1768199,h1768199,True.intro⟩

theorem prime_137 : Nat.Prime 137 := by
  decide +kernel

theorem prime_47653 : Nat.Prime 47653 := by
  apply prime_of_checked 47653 13 [2,2,3,11,19,19] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 47653)^((47653-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 47653)^((47653-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 47653)^((47653-1)/11)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (13 : ZMod 47653)^((47653-1)/19)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_19,h19,prime_19,h19,True.intro⟩

theorem prime_127 : Nat.Prime 127 := by
  decide +kernel

theorem prime_78233 : Nat.Prime 78233 := by
  apply prime_of_checked 78233 3 [2,2,2,7,11,127] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 78233)^((78233-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 78233)^((78233-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 78233)^((78233-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (3 : ZMod 78233)^((78233-1)/127)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_11,h11,prime_127,h127,True.intro⟩

theorem prime_2042964357653 : Nat.Prime 2042964357653 := by
  apply prime_of_checked 2042964357653 2 [2,2,137,47653,78233] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2042964357653)^((2042964357653-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (2 : ZMod 2042964357653)^((2042964357653-1)/137)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47653 : (2 : ZMod 2042964357653)^((2042964357653-1)/47653)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h78233 : (2 : ZMod 2042964357653)^((2042964357653-1)/78233)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_137,h137,prime_47653,h47653,prime_78233,h78233,True.intro⟩

theorem prime_3607 : Nat.Prime 3607 := by
  decide +kernel

theorem prime_9887 : Nat.Prime 9887 := by
  decide +kernel

theorem prime_731639 : Nat.Prime 731639 := by
  apply prime_of_checked 731639 17 [2,37,9887] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 731639)^((731639-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (17 : ZMod 731639)^((731639-1)/37)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9887 : (17 : ZMod 731639)^((731639-1)/9887)≠1 := power_ne_one [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_9887,h9887,True.intro⟩

theorem prime_1187559842851 : Nat.Prime 1187559842851 := by
  apply prime_of_checked 1187559842851 7 [2,3,3,5,5,3607,731639] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 1187559842851)^((1187559842851-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1187559842851)^((1187559842851-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1187559842851)^((1187559842851-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3607 : (7 : ZMod 1187559842851)^((1187559842851-1)/3607)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h731639 : (7 : ZMod 1187559842851)^((1187559842851-1)/731639)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_3607,h3607,prime_731639,h731639,True.intro⟩

theorem prime_83 : Nat.Prime 83 := by
  decide +kernel

theorem prime_42704953 : Nat.Prime 42704953 := by
  apply prime_of_checked 42704953 5 [2,2,2,3,17,17,47,131] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 42704953)^((42704953-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 42704953)^((42704953-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 42704953)^((42704953-1)/17)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 42704953)^((42704953-1)/47)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 42704953)^((42704953-1)/131)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_17,h17,prime_17,h17,prime_47,h47,prime_131,h131,True.intro⟩

theorem prime_1134243551681 : Nat.Prime 1134243551681 := by
  apply prime_of_checked 1134243551681 3 [2,2,2,2,2,2,5,83,42704953] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1134243551681)^((1134243551681-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1134243551681)^((1134243551681-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 1134243551681)^((1134243551681-1)/83)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h42704953 : (3 : ZMod 1134243551681)^((1134243551681-1)/42704953)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_83,h83,prime_42704953,h42704953,True.intro⟩

theorem prime_163 : Nat.Prime 163 := by
  decide +kernel

theorem prime_97687 : Nat.Prime 97687 := by
  apply prime_of_checked 97687 5 [2,3,3,3,3,3,3,67] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 97687)^((97687-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 97687)^((97687-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 97687)^((97687-1)/67)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_67,h67,True.intro⟩

theorem prime_586123 : Nat.Prime 586123 := by
  apply prime_of_checked 586123 2 [2,3,97687] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 586123)^((586123-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 586123)^((586123-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97687 : (2 : ZMod 586123)^((586123-1)/97687)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_97687,h97687,True.intro⟩

theorem prime_14066953 : Nat.Prime 14066953 := by
  apply prime_of_checked 14066953 5 [2,2,2,3,586123] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 14066953)^((14066953-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 14066953)^((14066953-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h586123 : (5 : ZMod 14066953)^((14066953-1)/586123)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_586123,h586123,True.intro⟩

theorem prime_123817320307 : Nat.Prime 123817320307 := by
  apply prime_of_checked 123817320307 2 [2,3,3,3,163,14066953] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 123817320307)^((123817320307-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 123817320307)^((123817320307-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 123817320307)^((123817320307-1)/163)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h14066953 : (2 : ZMod 123817320307)^((123817320307-1)/14066953)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_163,h163,prime_14066953,h14066953,True.intro⟩

theorem prime_495269281229 : Nat.Prime 495269281229 := by
  apply prime_of_checked 495269281229 2 [2,2,123817320307] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 495269281229)^((495269281229-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h123817320307 : (2 : ZMod 495269281229)^((495269281229-1)/123817320307)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_123817320307,h123817320307,True.intro⟩

end A154258.FourthWindowPrimes
