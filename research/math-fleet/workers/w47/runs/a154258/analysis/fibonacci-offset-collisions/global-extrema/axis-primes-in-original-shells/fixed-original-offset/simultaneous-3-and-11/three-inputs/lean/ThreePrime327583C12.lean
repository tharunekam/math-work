import Mathlib
import ThreePrime327583C11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime107310618281 : Nat.Prime 107310618281 := by
  apply prime_of_checked 107310618281 3 [2,2,2,5,229,11715133] (by decide +kernel)
  · exact @power_one 107310618281 3 (107310618281-1) [false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310618281)^((107310618281-1)/2) ≠ 1 :=
      @power_ne_one 107310618281 3 ((107310618281-1)/2) [false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 107310618281)^((107310618281-1)/5) ≠ 1 :=
      @power_ne_one 107310618281 3 ((107310618281-1)/5) [false,false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (3 : ZMod 107310618281)^((107310618281-1)/229) ≠ 1 :=
      @power_ne_one 107310618281 3 ((107310618281-1)/229) [false,false,false,true,false,false,false,true,true,false,false,true,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11715133 : (3 : ZMod 107310618281)^((107310618281-1)/11715133) ≠ 1 :=
      @power_ne_one 107310618281 3 ((107310618281-1)/11715133) [false,false,false,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime229,h229,prime11715133,h11715133,True.intro⟩

theorem prime107310619147 : Nat.Prime 107310619147 := by
  apply prime_of_checked 107310619147 5 [2,3,17885103191] (by decide +kernel)
  · exact @power_one 107310619147 5 (107310619147-1) [false,true,false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107310619147)^((107310619147-1)/2) ≠ 1 :=
      @power_ne_one 107310619147 5 ((107310619147-1)/2) [true,false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 107310619147)^((107310619147-1)/3) ≠ 1 :=
      @power_ne_one 107310619147 5 ((107310619147-1)/3) [false,true,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17885103191 : (5 : ZMod 107310619147)^((107310619147-1)/17885103191) ≠ 1 :=
      @power_ne_one 107310619147 5 ((107310619147-1)/17885103191) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17885103191,h17885103191,True.intro⟩

theorem prime107310620299 : Nat.Prime 107310620299 := by
  apply prime_of_checked 107310620299 7 [2,3,7,2555014769] (by decide +kernel)
  · exact @power_one 107310620299 7 (107310620299-1) [false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 107310620299)^((107310620299-1)/2) ≠ 1 :=
      @power_ne_one 107310620299 7 ((107310620299-1)/2) [true,false,true,false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 107310620299)^((107310620299-1)/3) ≠ 1 :=
      @power_ne_one 107310620299 7 ((107310620299-1)/3) [false,true,true,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 107310620299)^((107310620299-1)/7) ≠ 1 :=
      @power_ne_one 107310620299 7 ((107310620299-1)/7) [false,true,true,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2555014769 : (7 : ZMod 107310620299)^((107310620299-1)/2555014769) ≠ 1 :=
      @power_ne_one 107310620299 7 ((107310620299-1)/2555014769) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime2555014769,h2555014769,True.intro⟩

theorem prime107310620359 : Nat.Prime 107310620359 := by
  apply prime_of_checked 107310620359 3 [2,3,3,23,53,107,45707] (by decide +kernel)
  · exact @power_one 107310620359 3 (107310620359-1) [false,true,true,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310620359)^((107310620359-1)/2) ≠ 1 :=
      @power_ne_one 107310620359 3 ((107310620359-1)/2) [true,true,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 107310620359)^((107310620359-1)/3) ≠ 1 :=
      @power_ne_one 107310620359 3 ((107310620359-1)/3) [false,true,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 107310620359)^((107310620359-1)/23) ≠ 1 :=
      @power_ne_one 107310620359 3 ((107310620359-1)/23) [false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 107310620359)^((107310620359-1)/53) ≠ 1 :=
      @power_ne_one 107310620359 3 ((107310620359-1)/53) [false,true,true,true,false,true,true,false,false,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 107310620359)^((107310620359-1)/107) ≠ 1 :=
      @power_ne_one 107310620359 3 ((107310620359-1)/107) [false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h45707 : (3 : ZMod 107310620359)^((107310620359-1)/45707) ≠ 1 :=
      @power_ne_one 107310620359 3 ((107310620359-1)/45707) [false,true,false,false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime23,h23,prime53,h53,prime107,h107,prime45707,h45707,True.intro⟩

theorem prime107310620503 : Nat.Prime 107310620503 := by
  apply prime_of_checked 107310620503 3 [2,3,3,3,131,15169723] (by decide +kernel)
  · exact @power_one 107310620503 3 (107310620503-1) [false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310620503)^((107310620503-1)/2) ≠ 1 :=
      @power_ne_one 107310620503 3 ((107310620503-1)/2) [true,true,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 107310620503)^((107310620503-1)/3) ≠ 1 :=
      @power_ne_one 107310620503 3 ((107310620503-1)/3) [false,true,false,false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 107310620503)^((107310620503-1)/131) ≠ 1 :=
      @power_ne_one 107310620503 3 ((107310620503-1)/131) [false,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h15169723 : (3 : ZMod 107310620503)^((107310620503-1)/15169723) ≠ 1 :=
      @power_ne_one 107310620503 3 ((107310620503-1)/15169723) [false,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime131,h131,prime15169723,h15169723,True.intro⟩

theorem prime107310620671 : Nat.Prime 107310620671 := by
  apply prime_of_checked 107310620671 3 [2,3,5,11,29,11213231] (by decide +kernel)
  · exact @power_one 107310620671 3 (107310620671-1) [false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310620671)^((107310620671-1)/2) ≠ 1 :=
      @power_ne_one 107310620671 3 ((107310620671-1)/2) [true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 107310620671)^((107310620671-1)/3) ≠ 1 :=
      @power_ne_one 107310620671 3 ((107310620671-1)/3) [false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 107310620671)^((107310620671-1)/5) ≠ 1 :=
      @power_ne_one 107310620671 3 ((107310620671-1)/5) [false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 107310620671)^((107310620671-1)/11) ≠ 1 :=
      @power_ne_one 107310620671 3 ((107310620671-1)/11) [false,true,false,true,true,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 107310620671)^((107310620671-1)/29) ≠ 1 :=
      @power_ne_one 107310620671 3 ((107310620671-1)/29) [false,true,true,false,true,false,false,true,true,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11213231 : (3 : ZMod 107310620671)^((107310620671-1)/11213231) ≠ 1 :=
      @power_ne_one 107310620671 3 ((107310620671-1)/11213231) [false,true,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime29,h29,prime11213231,h11213231,True.intro⟩

theorem prime107310621289 : Nat.Prime 107310621289 := by
  apply prime_of_checked 107310621289 17 [2,2,2,3,13,67,131,149,263] (by decide +kernel)
  · exact @power_one 107310621289 17 (107310621289-1) [false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 107310621289)^((107310621289-1)/2) ≠ 1 :=
      @power_ne_one 107310621289 17 ((107310621289-1)/2) [false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 107310621289)^((107310621289-1)/3) ≠ 1 :=
      @power_ne_one 107310621289 17 ((107310621289-1)/3) [false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 107310621289)^((107310621289-1)/13) ≠ 1 :=
      @power_ne_one 107310621289 17 ((107310621289-1)/13) [false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (17 : ZMod 107310621289)^((107310621289-1)/67) ≠ 1 :=
      @power_ne_one 107310621289 17 ((107310621289-1)/67) [false,false,false,true,true,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (17 : ZMod 107310621289)^((107310621289-1)/131) ≠ 1 :=
      @power_ne_one 107310621289 17 ((107310621289-1)/131) [false,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (17 : ZMod 107310621289)^((107310621289-1)/149) ≠ 1 :=
      @power_ne_one 107310621289 17 ((107310621289-1)/149) [false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h263 : (17 : ZMod 107310621289)^((107310621289-1)/263) ≠ 1 :=
      @power_ne_one 107310621289 17 ((107310621289-1)/263) [false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime67,h67,prime131,h131,prime149,h149,prime263,h263,True.intro⟩

theorem prime107310621689 : Nat.Prime 107310621689 := by
  apply prime_of_checked 107310621689 3 [2,2,2,103,130231337] (by decide +kernel)
  · exact @power_one 107310621689 3 (107310621689-1) [false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107310621689)^((107310621689-1)/2) ≠ 1 :=
      @power_ne_one 107310621689 3 ((107310621689-1)/2) [false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (3 : ZMod 107310621689)^((107310621689-1)/103) ≠ 1 :=
      @power_ne_one 107310621689 3 ((107310621689-1)/103) [false,false,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h130231337 : (3 : ZMod 107310621689)^((107310621689-1)/130231337) ≠ 1 :=
      @power_ne_one 107310621689 3 ((107310621689-1)/130231337) [false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime103,h103,prime130231337,h130231337,True.intro⟩

theorem prime107310621763 : Nat.Prime 107310621763 := by
  apply prime_of_checked 107310621763 2 [2,3,3,5961701209] (by decide +kernel)
  · exact @power_one 107310621763 2 (107310621763-1) [false,true,false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107310621763)^((107310621763-1)/2) ≠ 1 :=
      @power_ne_one 107310621763 2 ((107310621763-1)/2) [true,false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 107310621763)^((107310621763-1)/3) ≠ 1 :=
      @power_ne_one 107310621763 2 ((107310621763-1)/3) [false,true,true,false,true,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5961701209 : (2 : ZMod 107310621763)^((107310621763-1)/5961701209) ≠ 1 :=
      @power_ne_one 107310621763 2 ((107310621763-1)/5961701209) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5961701209,h5961701209,True.intro⟩

end A154258.ThreePrime327583
