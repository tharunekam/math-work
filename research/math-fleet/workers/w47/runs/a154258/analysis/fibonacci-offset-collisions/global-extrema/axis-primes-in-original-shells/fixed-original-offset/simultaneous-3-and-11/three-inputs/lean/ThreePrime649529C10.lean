import Mathlib
import ThreePrime649529C9
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime5859535771 : Nat.Prime 5859535771 := by
  apply prime_of_checked 5859535771 2 [2,3,3,5,11,5918723] (by decide +kernel)
  · exact @power_one 5859535771 2 (5859535771-1) [false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5859535771)^((5859535771-1)/2) ≠ 1 :=
      @power_ne_one 5859535771 2 ((5859535771-1)/2) [true,false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5859535771)^((5859535771-1)/3) ≠ 1 :=
      @power_ne_one 5859535771 2 ((5859535771-1)/3) [false,true,true,true,true,false,true,true,true,true,false,false,false,true,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5859535771)^((5859535771-1)/5) ≠ 1 :=
      @power_ne_one 5859535771 2 ((5859535771-1)/5) [false,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 5859535771)^((5859535771-1)/11) ≠ 1 :=
      @power_ne_one 5859535771 2 ((5859535771-1)/11) [false,true,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5918723 : (2 : ZMod 5859535771)^((5859535771-1)/5918723) ≠ 1 :=
      @power_ne_one 5859535771 2 ((5859535771-1)/5918723) [false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime11,h11,prime5918723,h5918723,True.intro⟩

theorem prime6392233763 : Nat.Prime 6392233763 := by
  apply prime_of_checked 6392233763 2 [2,3196116881] (by decide +kernel)
  · exact @power_one 6392233763 2 (6392233763-1) [false,true,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6392233763)^((6392233763-1)/2) ≠ 1 :=
      @power_ne_one 6392233763 2 ((6392233763-1)/2) [true,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3196116881 : (2 : ZMod 6392233763)^((6392233763-1)/3196116881) ≠ 1 :=
      @power_ne_one 6392233763 2 ((6392233763-1)/3196116881) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3196116881,h3196116881,True.intro⟩

theorem prime9124735987 : Nat.Prime 9124735987 := by
  apply prime_of_checked 9124735987 3 [2,3,3,181,653,4289] (by decide +kernel)
  · exact @power_one 9124735987 3 (9124735987-1) [false,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 9124735987)^((9124735987-1)/2) ≠ 1 :=
      @power_ne_one 9124735987 3 ((9124735987-1)/2) [true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 9124735987)^((9124735987-1)/3) ≠ 1 :=
      @power_ne_one 9124735987 3 ((9124735987-1)/3) [false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 9124735987)^((9124735987-1)/181) ≠ 1 :=
      @power_ne_one 9124735987 3 ((9124735987-1)/181) [false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h653 : (3 : ZMod 9124735987)^((9124735987-1)/653) ≠ 1 :=
      @power_ne_one 9124735987 3 ((9124735987-1)/653) [false,true,false,true,true,true,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4289 : (3 : ZMod 9124735987)^((9124735987-1)/4289) ≠ 1 :=
      @power_ne_one 9124735987 3 ((9124735987-1)/4289) [false,true,false,false,true,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime181,h181,prime653,h653,prime4289,h4289,True.intro⟩

theorem prime10034629223 : Nat.Prime 10034629223 := by
  apply prime_of_checked 10034629223 5 [2,1171,4284641] (by decide +kernel)
  · exact @power_one 10034629223 5 (10034629223-1) [false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 10034629223)^((10034629223-1)/2) ≠ 1 :=
      @power_ne_one 10034629223 5 ((10034629223-1)/2) [true,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1171 : (5 : ZMod 10034629223)^((10034629223-1)/1171) ≠ 1 :=
      @power_ne_one 10034629223 5 ((10034629223-1)/1171) [false,true,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4284641 : (5 : ZMod 10034629223)^((10034629223-1)/4284641) ≠ 1 :=
      @power_ne_one 10034629223 5 ((10034629223-1)/4284641) [false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1171,h1171,prime4284641,h4284641,True.intro⟩

theorem prime11227753079 : Nat.Prime 11227753079 := by
  apply prime_of_checked 11227753079 7 [2,139,40387601] (by decide +kernel)
  · exact @power_one 11227753079 7 (11227753079-1) [false,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 11227753079)^((11227753079-1)/2) ≠ 1 :=
      @power_ne_one 11227753079 7 ((11227753079-1)/2) [true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (7 : ZMod 11227753079)^((11227753079-1)/139) ≠ 1 :=
      @power_ne_one 11227753079 7 ((11227753079-1)/139) [false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h40387601 : (7 : ZMod 11227753079)^((11227753079-1)/40387601) ≠ 1 :=
      @power_ne_one 11227753079 7 ((11227753079-1)/40387601) [false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime139,h139,prime40387601,h40387601,True.intro⟩

theorem prime12116446717 : Nat.Prime 12116446717 := by
  apply prime_of_checked 12116446717 2 [2,2,3,11,91791263] (by decide +kernel)
  · exact @power_one 12116446717 2 (12116446717-1) [false,false,true,true,true,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12116446717)^((12116446717-1)/2) ≠ 1 :=
      @power_ne_one 12116446717 2 ((12116446717-1)/2) [false,true,true,true,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12116446717)^((12116446717-1)/3) ≠ 1 :=
      @power_ne_one 12116446717 2 ((12116446717-1)/3) [false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 12116446717)^((12116446717-1)/11) ≠ 1 :=
      @power_ne_one 12116446717 2 ((12116446717-1)/11) [false,false,true,false,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h91791263 : (2 : ZMod 12116446717)^((12116446717-1)/91791263) ≠ 1 :=
      @power_ne_one 12116446717 2 ((12116446717-1)/91791263) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime91791263,h91791263,True.intro⟩

theorem prime12408468277 : Nat.Prime 12408468277 := by
  apply prime_of_checked 12408468277 11 [2,2,3,11801,87623] (by decide +kernel)
  · exact @power_one 12408468277 11 (12408468277-1) [false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 12408468277)^((12408468277-1)/2) ≠ 1 :=
      @power_ne_one 12408468277 11 ((12408468277-1)/2) [false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 12408468277)^((12408468277-1)/3) ≠ 1 :=
      @power_ne_one 12408468277 11 ((12408468277-1)/3) [false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,false,false,false,true,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11801 : (11 : ZMod 12408468277)^((12408468277-1)/11801) ≠ 1 :=
      @power_ne_one 12408468277 11 ((12408468277-1)/11801) [false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h87623 : (11 : ZMod 12408468277)^((12408468277-1)/87623) ≠ 1 :=
      @power_ne_one 12408468277 11 ((12408468277-1)/87623) [false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11801,h11801,prime87623,h87623,True.intro⟩

theorem prime13685912749 : Nat.Prime 13685912749 := by
  apply prime_of_checked 13685912749 2 [2,2,3,3,97,3919219] (by decide +kernel)
  · exact @power_one 13685912749 2 (13685912749-1) [false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13685912749)^((13685912749-1)/2) ≠ 1 :=
      @power_ne_one 13685912749 2 ((13685912749-1)/2) [false,true,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 13685912749)^((13685912749-1)/3) ≠ 1 :=
      @power_ne_one 13685912749 2 ((13685912749-1)/3) [false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 13685912749)^((13685912749-1)/97) ≠ 1 :=
      @power_ne_one 13685912749 2 ((13685912749-1)/97) [false,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3919219 : (2 : ZMod 13685912749)^((13685912749-1)/3919219) ≠ 1 :=
      @power_ne_one 13685912749 2 ((13685912749-1)/3919219) [false,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime97,h97,prime3919219,h3919219,True.intro⟩

theorem prime13890581059 : Nat.Prime 13890581059 := by
  apply prime_of_checked 13890581059 2 [2,3,127,18229109] (by decide +kernel)
  · exact @power_one 13890581059 2 (13890581059-1) [false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 13890581059)^((13890581059-1)/2) ≠ 1 :=
      @power_ne_one 13890581059 2 ((13890581059-1)/2) [true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 13890581059)^((13890581059-1)/3) ≠ 1 :=
      @power_ne_one 13890581059 2 ((13890581059-1)/3) [false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 13890581059)^((13890581059-1)/127) ≠ 1 :=
      @power_ne_one 13890581059 2 ((13890581059-1)/127) [false,true,true,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18229109 : (2 : ZMod 13890581059)^((13890581059-1)/18229109) ≠ 1 :=
      @power_ne_one 13890581059 2 ((13890581059-1)/18229109) [false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime127,h127,prime18229109,h18229109,True.intro⟩

theorem prime14062930727 : Nat.Prime 14062930727 := by
  apply prime_of_checked 14062930727 5 [2,13,127,1877,2269] (by decide +kernel)
  · exact @power_one 14062930727 5 (14062930727-1) [false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 14062930727)^((14062930727-1)/2) ≠ 1 :=
      @power_ne_one 14062930727 5 ((14062930727-1)/2) [true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 14062930727)^((14062930727-1)/13) ≠ 1 :=
      @power_ne_one 14062930727 5 ((14062930727-1)/13) [false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (5 : ZMod 14062930727)^((14062930727-1)/127) ≠ 1 :=
      @power_ne_one 14062930727 5 ((14062930727-1)/127) [false,true,false,true,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1877 : (5 : ZMod 14062930727)^((14062930727-1)/1877) ≠ 1 :=
      @power_ne_one 14062930727 5 ((14062930727-1)/1877) [false,true,true,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2269 : (5 : ZMod 14062930727)^((14062930727-1)/2269) ≠ 1 :=
      @power_ne_one 14062930727 5 ((14062930727-1)/2269) [false,true,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime127,h127,prime1877,h1877,prime2269,h2269,True.intro⟩

theorem prime17826893897 : Nat.Prime 17826893897 := by
  apply prime_of_checked 17826893897 3 [2,2,2,7,59,1367,3947] (by decide +kernel)
  · exact @power_one 17826893897 3 (17826893897-1) [false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 17826893897)^((17826893897-1)/2) ≠ 1 :=
      @power_ne_one 17826893897 3 ((17826893897-1)/2) [false,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 17826893897)^((17826893897-1)/7) ≠ 1 :=
      @power_ne_one 17826893897 3 ((17826893897-1)/7) [false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 17826893897)^((17826893897-1)/59) ≠ 1 :=
      @power_ne_one 17826893897 3 ((17826893897-1)/59) [false,false,false,true,true,false,true,false,false,false,true,false,true,true,true,false,false,true,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1367 : (3 : ZMod 17826893897)^((17826893897-1)/1367) ≠ 1 :=
      @power_ne_one 17826893897 3 ((17826893897-1)/1367) [false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3947 : (3 : ZMod 17826893897)^((17826893897-1)/3947) ≠ 1 :=
      @power_ne_one 17826893897 3 ((17826893897-1)/3947) [false,false,false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime59,h59,prime1367,h1367,prime3947,h3947,True.intro⟩

theorem prime23377710217 : Nat.Prime 23377710217 := by
  apply prime_of_checked 23377710217 10 [2,2,2,3,7,53,67,149,263] (by decide +kernel)
  · exact @power_one 23377710217 10 (23377710217-1) [false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 23377710217)^((23377710217-1)/2) ≠ 1 :=
      @power_ne_one 23377710217 10 ((23377710217-1)/2) [false,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 23377710217)^((23377710217-1)/3) ≠ 1 :=
      @power_ne_one 23377710217 10 ((23377710217-1)/3) [false,false,false,true,true,false,true,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 23377710217)^((23377710217-1)/7) ≠ 1 :=
      @power_ne_one 23377710217 10 ((23377710217-1)/7) [false,false,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (10 : ZMod 23377710217)^((23377710217-1)/53) ≠ 1 :=
      @power_ne_one 23377710217 10 ((23377710217-1)/53) [false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (10 : ZMod 23377710217)^((23377710217-1)/67) ≠ 1 :=
      @power_ne_one 23377710217 10 ((23377710217-1)/67) [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (10 : ZMod 23377710217)^((23377710217-1)/149) ≠ 1 :=
      @power_ne_one 23377710217 10 ((23377710217-1)/149) [false,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h263 : (10 : ZMod 23377710217)^((23377710217-1)/263) ≠ 1 :=
      @power_ne_one 23377710217 10 ((23377710217-1)/263) [false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime53,h53,prime67,h67,prime149,h149,prime263,h263,True.intro⟩

theorem prime26232110789 : Nat.Prime 26232110789 := by
  apply prime_of_checked 26232110789 2 [2,2,13,23,151,145253] (by decide +kernel)
  · exact @power_one 26232110789 2 (26232110789-1) [false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 26232110789)^((26232110789-1)/2) ≠ 1 :=
      @power_ne_one 26232110789 2 ((26232110789-1)/2) [false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 26232110789)^((26232110789-1)/13) ≠ 1 :=
      @power_ne_one 26232110789 2 ((26232110789-1)/13) [false,false,true,false,true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 26232110789)^((26232110789-1)/23) ≠ 1 :=
      @power_ne_one 26232110789 2 ((26232110789-1)/23) [false,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (2 : ZMod 26232110789)^((26232110789-1)/151) ≠ 1 :=
      @power_ne_one 26232110789 2 ((26232110789-1)/151) [false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h145253 : (2 : ZMod 26232110789)^((26232110789-1)/145253) ≠ 1 :=
      @power_ne_one 26232110789 2 ((26232110789-1)/145253) [false,false,true,false,true,true,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime23,h23,prime151,h151,prime145253,h145253,True.intro⟩

theorem prime26297002783 : Nat.Prime 26297002783 := by
  apply prime_of_checked 26297002783 3 [2,3,3,3,19,25630607] (by decide +kernel)
  · exact @power_one 26297002783 3 (26297002783-1) [false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 26297002783)^((26297002783-1)/2) ≠ 1 :=
      @power_ne_one 26297002783 3 ((26297002783-1)/2) [true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 26297002783)^((26297002783-1)/3) ≠ 1 :=
      @power_ne_one 26297002783 3 ((26297002783-1)/3) [false,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 26297002783)^((26297002783-1)/19) ≠ 1 :=
      @power_ne_one 26297002783 3 ((26297002783-1)/19) [false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h25630607 : (3 : ZMod 26297002783)^((26297002783-1)/25630607) ≠ 1 :=
      @power_ne_one 26297002783 3 ((26297002783-1)/25630607) [false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime19,h19,prime25630607,h25630607,True.intro⟩

theorem prime26367933547 : Nat.Prime 26367933547 := by
  apply prime_of_checked 26367933547 2 [2,3,3,9281,157837] (by decide +kernel)
  · exact @power_one 26367933547 2 (26367933547-1) [false,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 26367933547)^((26367933547-1)/2) ≠ 1 :=
      @power_ne_one 26367933547 2 ((26367933547-1)/2) [true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 26367933547)^((26367933547-1)/3) ≠ 1 :=
      @power_ne_one 26367933547 2 ((26367933547-1)/3) [false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9281 : (2 : ZMod 26367933547)^((26367933547-1)/9281) ≠ 1 :=
      @power_ne_one 26367933547 2 ((26367933547-1)/9281) [false,true,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h157837 : (2 : ZMod 26367933547)^((26367933547-1)/157837) ≠ 1 :=
      @power_ne_one 26367933547 2 ((26367933547-1)/157837) [false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime9281,h9281,prime157837,h157837,True.intro⟩

theorem prime26367982813 : Nat.Prime 26367982813 := by
  apply prime_of_checked 26367982813 5 [2,2,3,3,3,3,41,73,27191] (by decide +kernel)
  · exact @power_one 26367982813 5 (26367982813-1) [false,false,true,true,true,false,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 26367982813)^((26367982813-1)/2) ≠ 1 :=
      @power_ne_one 26367982813 5 ((26367982813-1)/2) [false,true,true,true,false,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 26367982813)^((26367982813-1)/3) ≠ 1 :=
      @power_ne_one 26367982813 5 ((26367982813-1)/3) [false,false,true,false,true,true,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 26367982813)^((26367982813-1)/41) ≠ 1 :=
      @power_ne_one 26367982813 5 ((26367982813-1)/41) [false,false,true,true,true,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 26367982813)^((26367982813-1)/73) ≠ 1 :=
      @power_ne_one 26367982813 5 ((26367982813-1)/73) [false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h27191 : (5 : ZMod 26367982813)^((26367982813-1)/27191) ≠ 1 :=
      @power_ne_one 26367982813 5 ((26367982813-1)/27191) [false,false,true,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime41,h41,prime73,h73,prime27191,h27191,True.intro⟩

theorem prime30133785107 : Nat.Prime 30133785107 := by
  apply prime_of_checked 30133785107 2 [2,1213,2293,5417] (by decide +kernel)
  · exact @power_one 30133785107 2 (30133785107-1) [false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 30133785107)^((30133785107-1)/2) ≠ 1 :=
      @power_ne_one 30133785107 2 ((30133785107-1)/2) [true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1213 : (2 : ZMod 30133785107)^((30133785107-1)/1213) ≠ 1 :=
      @power_ne_one 30133785107 2 ((30133785107-1)/1213) [false,true,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2293 : (2 : ZMod 30133785107)^((30133785107-1)/2293) ≠ 1 :=
      @power_ne_one 30133785107 2 ((30133785107-1)/2293) [false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5417 : (2 : ZMod 30133785107)^((30133785107-1)/5417) ≠ 1 :=
      @power_ne_one 30133785107 2 ((30133785107-1)/5417) [false,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1213,h1213,prime2293,h2293,prime5417,h5417,True.intro⟩

theorem prime41716365241 : Nat.Prime 41716365241 := by
  apply prime_of_checked 41716365241 14 [2,2,2,3,5,11,61,71,7297] (by decide +kernel)
  · exact @power_one 41716365241 14 (41716365241-1) [false,false,false,true,true,true,false,true,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 41716365241)^((41716365241-1)/2) ≠ 1 :=
      @power_ne_one 41716365241 14 ((41716365241-1)/2) [false,false,true,true,true,false,true,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 41716365241)^((41716365241-1)/3) ≠ 1 :=
      @power_ne_one 41716365241 14 ((41716365241-1)/3) [false,false,false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 41716365241)^((41716365241-1)/5) ≠ 1 :=
      @power_ne_one 41716365241 14 ((41716365241-1)/5) [false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (14 : ZMod 41716365241)^((41716365241-1)/11) ≠ 1 :=
      @power_ne_one 41716365241 14 ((41716365241-1)/11) [false,false,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (14 : ZMod 41716365241)^((41716365241-1)/61) ≠ 1 :=
      @power_ne_one 41716365241 14 ((41716365241-1)/61) [false,false,false,true,true,false,false,false,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (14 : ZMod 41716365241)^((41716365241-1)/71) ≠ 1 :=
      @power_ne_one 41716365241 14 ((41716365241-1)/71) [false,false,false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7297 : (14 : ZMod 41716365241)^((41716365241-1)/7297) ≠ 1 :=
      @power_ne_one 41716365241 14 ((41716365241-1)/7297) [false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime61,h61,prime71,h71,prime7297,h7297,True.intro⟩

theorem prime41952543823 : Nat.Prime 41952543823 := by
  apply prime_of_checked 41952543823 3 [2,3,3,7,43,7743179] (by decide +kernel)
  · exact @power_one 41952543823 3 (41952543823-1) [false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 41952543823)^((41952543823-1)/2) ≠ 1 :=
      @power_ne_one 41952543823 3 ((41952543823-1)/2) [true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 41952543823)^((41952543823-1)/3) ≠ 1 :=
      @power_ne_one 41952543823 3 ((41952543823-1)/3) [false,true,false,true,true,false,false,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 41952543823)^((41952543823-1)/7) ≠ 1 :=
      @power_ne_one 41952543823 3 ((41952543823-1)/7) [false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 41952543823)^((41952543823-1)/43) ≠ 1 :=
      @power_ne_one 41952543823 3 ((41952543823-1)/43) [false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7743179 : (3 : ZMod 41952543823)^((41952543823-1)/7743179) ≠ 1 :=
      @power_ne_one 41952543823 3 ((41952543823-1)/7743179) [false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime43,h43,prime7743179,h7743179,True.intro⟩

theorem prime52727765681 : Nat.Prime 52727765681 := by
  apply prime_of_checked 52727765681 3 [2,2,2,2,5,73,599,15073] (by decide +kernel)
  · exact @power_one 52727765681 3 (52727765681-1) [false,false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 52727765681)^((52727765681-1)/2) ≠ 1 :=
      @power_ne_one 52727765681 3 ((52727765681-1)/2) [false,false,false,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 52727765681)^((52727765681-1)/5) ≠ 1 :=
      @power_ne_one 52727765681 3 ((52727765681-1)/5) [false,false,false,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 52727765681)^((52727765681-1)/73) ≠ 1 :=
      @power_ne_one 52727765681 3 ((52727765681-1)/73) [false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h599 : (3 : ZMod 52727765681)^((52727765681-1)/599) ≠ 1 :=
      @power_ne_one 52727765681 3 ((52727765681-1)/599) [false,false,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15073 : (3 : ZMod 52727765681)^((52727765681-1)/15073) ≠ 1 :=
      @power_ne_one 52727765681 3 ((52727765681-1)/15073) [false,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime73,h73,prime599,h599,prime15073,h15073,True.intro⟩

theorem prime52735867091 : Nat.Prime 52735867091 := by
  apply prime_of_checked 52735867091 2 [2,5,18743,281363] (by decide +kernel)
  · exact @power_one 52735867091 2 (52735867091-1) [false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 52735867091)^((52735867091-1)/2) ≠ 1 :=
      @power_ne_one 52735867091 2 ((52735867091-1)/2) [true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 52735867091)^((52735867091-1)/5) ≠ 1 :=
      @power_ne_one 52735867091 2 ((52735867091-1)/5) [false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18743 : (2 : ZMod 52735867091)^((52735867091-1)/18743) ≠ 1 :=
      @power_ne_one 52735867091 2 ((52735867091-1)/18743) [false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h281363 : (2 : ZMod 52735867091)^((52735867091-1)/281363) ≠ 1 :=
      @power_ne_one 52735867091 2 ((52735867091-1)/281363) [false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime18743,h18743,prime281363,h281363,True.intro⟩

theorem prime56138946169 : Nat.Prime 56138946169 := by
  apply prime_of_checked 56138946169 7 [2,2,2,3,691,3385127] (by decide +kernel)
  · exact @power_one 56138946169 7 (56138946169-1) [false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 56138946169)^((56138946169-1)/2) ≠ 1 :=
      @power_ne_one 56138946169 7 ((56138946169-1)/2) [false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 56138946169)^((56138946169-1)/3) ≠ 1 :=
      @power_ne_one 56138946169 7 ((56138946169-1)/3) [false,false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h691 : (7 : ZMod 56138946169)^((56138946169-1)/691) ≠ 1 :=
      @power_ne_one 56138946169 7 ((56138946169-1)/691) [false,false,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3385127 : (7 : ZMod 56138946169)^((56138946169-1)/3385127) ≠ 1 :=
      @power_ne_one 56138946169 7 ((56138946169-1)/3385127) [false,false,false,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime691,h691,prime3385127,h3385127,True.intro⟩

theorem prime56452483553 : Nat.Prime 56452483553 := by
  apply prime_of_checked 56452483553 3 [2,2,2,2,2,89,19821799] (by decide +kernel)
  · exact @power_one 56452483553 3 (56452483553-1) [false,false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 56452483553)^((56452483553-1)/2) ≠ 1 :=
      @power_ne_one 56452483553 3 ((56452483553-1)/2) [false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 56452483553)^((56452483553-1)/89) ≠ 1 :=
      @power_ne_one 56452483553 3 ((56452483553-1)/89) [false,false,false,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19821799 : (3 : ZMod 56452483553)^((56452483553-1)/19821799) ≠ 1 :=
      @power_ne_one 56452483553 3 ((56452483553-1)/19821799) [false,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime89,h89,prime19821799,h19821799,True.intro⟩

theorem prime56452617761 : Nat.Prime 56452617761 := by
  apply prime_of_checked 56452617761 3 [2,2,2,2,2,5,7,7,11,11,59509] (by decide +kernel)
  · exact @power_one 56452617761 3 (56452617761-1) [false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 56452617761)^((56452617761-1)/2) ≠ 1 :=
      @power_ne_one 56452617761 3 ((56452617761-1)/2) [false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 56452617761)^((56452617761-1)/5) ≠ 1 :=
      @power_ne_one 56452617761 3 ((56452617761-1)/5) [false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 56452617761)^((56452617761-1)/7) ≠ 1 :=
      @power_ne_one 56452617761 3 ((56452617761-1)/7) [false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 56452617761)^((56452617761-1)/11) ≠ 1 :=
      @power_ne_one 56452617761 3 ((56452617761-1)/11) [false,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59509 : (3 : ZMod 56452617761)^((56452617761-1)/59509) ≠ 1 :=
      @power_ne_one 56452617761 3 ((56452617761-1)/59509) [false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime7,h7,prime11,h11,prime11,h11,prime59509,h59509,True.intro⟩

theorem prime56452625249 : Nat.Prime 56452625249 := by
  apply prime_of_checked 56452625249 3 [2,2,2,2,2,1764144539] (by decide +kernel)
  · exact @power_one 56452625249 3 (56452625249-1) [false,false,false,false,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 56452625249)^((56452625249-1)/2) ≠ 1 :=
      @power_ne_one 56452625249 3 ((56452625249-1)/2) [false,false,false,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1764144539 : (3 : ZMod 56452625249)^((56452625249-1)/1764144539) ≠ 1 :=
      @power_ne_one 56452625249 3 ((56452625249-1)/1764144539) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime1764144539,h1764144539,True.intro⟩

theorem prime70314429071 : Nat.Prime 70314429071 := by
  apply prime_of_checked 70314429071 23 [2,5,23,883,346223] (by decide +kernel)
  · exact @power_one 70314429071 23 (70314429071-1) [false,true,true,true,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (23 : ZMod 70314429071)^((70314429071-1)/2) ≠ 1 :=
      @power_ne_one 70314429071 23 ((70314429071-1)/2) [true,true,true,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (23 : ZMod 70314429071)^((70314429071-1)/5) ≠ 1 :=
      @power_ne_one 70314429071 23 ((70314429071-1)/5) [false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (23 : ZMod 70314429071)^((70314429071-1)/23) ≠ 1 :=
      @power_ne_one 70314429071 23 ((70314429071-1)/23) [false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h883 : (23 : ZMod 70314429071)^((70314429071-1)/883) ≠ 1 :=
      @power_ne_one 70314429071 23 ((70314429071-1)/883) [false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h346223 : (23 : ZMod 70314429071)^((70314429071-1)/346223) ≠ 1 :=
      @power_ne_one 70314429071 23 ((70314429071-1)/346223) [false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime23,h23,prime883,h883,prime346223,h346223,True.intro⟩

theorem prime70314429253 : Nat.Prime 70314429253 := by
  apply prime_of_checked 70314429253 2 [2,2,3,5859535771] (by decide +kernel)
  · exact @power_one 70314429253 2 (70314429253-1) [false,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 70314429253)^((70314429253-1)/2) ≠ 1 :=
      @power_ne_one 70314429253 2 ((70314429253-1)/2) [false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 70314429253)^((70314429253-1)/3) ≠ 1 :=
      @power_ne_one 70314429253 2 ((70314429253-1)/3) [false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5859535771 : (2 : ZMod 70314429253)^((70314429253-1)/5859535771) ≠ 1 :=
      @power_ne_one 70314429253 2 ((70314429253-1)/5859535771) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5859535771,h5859535771,True.intro⟩

theorem prime157188543107 : Nat.Prime 157188543107 := by
  apply prime_of_checked 157188543107 2 [2,7,11227753079] (by decide +kernel)
  · exact @power_one 157188543107 2 (157188543107-1) [false,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 157188543107)^((157188543107-1)/2) ≠ 1 :=
      @power_ne_one 157188543107 2 ((157188543107-1)/2) [true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 157188543107)^((157188543107-1)/7) ≠ 1 :=
      @power_ne_one 157188543107 2 ((157188543107-1)/7) [false,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11227753079 : (2 : ZMod 157188543107)^((157188543107-1)/11227753079) ≠ 1 :=
      @power_ne_one 157188543107 2 ((157188543107-1)/11227753079) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime11227753079,h11227753079,True.intro⟩

theorem prime157456454819 : Nat.Prime 157456454819 := by
  apply prime_of_checked 157456454819 2 [2,13,31,53,3685951] (by decide +kernel)
  · exact @power_one 157456454819 2 (157456454819-1) [false,true,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 157456454819)^((157456454819-1)/2) ≠ 1 :=
      @power_ne_one 157456454819 2 ((157456454819-1)/2) [true,false,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 157456454819)^((157456454819-1)/13) ≠ 1 :=
      @power_ne_one 157456454819 2 ((157456454819-1)/13) [false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 157456454819)^((157456454819-1)/31) ≠ 1 :=
      @power_ne_one 157456454819 2 ((157456454819-1)/31) [false,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 157456454819)^((157456454819-1)/53) ≠ 1 :=
      @power_ne_one 157456454819 2 ((157456454819-1)/53) [false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3685951 : (2 : ZMod 157456454819)^((157456454819-1)/3685951) ≠ 1 :=
      @power_ne_one 157456454819 2 ((157456454819-1)/3685951) [false,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime31,h31,prime53,h53,prime3685951,h3685951,True.intro⟩

theorem prime157456456793 : Nat.Prime 157456456793 := by
  apply prime_of_checked 157456456793 5 [2,2,2,23,103,151,55021] (by decide +kernel)
  · exact @power_one 157456456793 5 (157456456793-1) [false,false,false,true,true,false,true,false,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 157456456793)^((157456456793-1)/2) ≠ 1 :=
      @power_ne_one 157456456793 5 ((157456456793-1)/2) [false,false,true,true,false,true,false,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 157456456793)^((157456456793-1)/23) ≠ 1 :=
      @power_ne_one 157456456793 5 ((157456456793-1)/23) [false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 157456456793)^((157456456793-1)/103) ≠ 1 :=
      @power_ne_one 157456456793 5 ((157456456793-1)/103) [false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (5 : ZMod 157456456793)^((157456456793-1)/151) ≠ 1 :=
      @power_ne_one 157456456793 5 ((157456456793-1)/151) [false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h55021 : (5 : ZMod 157456456793)^((157456456793-1)/55021) ≠ 1 :=
      @power_ne_one 157456456793 5 ((157456456793-1)/55021) [false,false,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime23,h23,prime103,h103,prime151,h151,prime55021,h55021,True.intro⟩

theorem prime167810175293 : Nat.Prime 167810175293 := by
  apply prime_of_checked 167810175293 2 [2,2,41952543823] (by decide +kernel)
  · exact @power_one 167810175293 2 (167810175293-1) [false,false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 167810175293)^((167810175293-1)/2) ≠ 1 :=
      @power_ne_one 167810175293 2 ((167810175293-1)/2) [false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41952543823 : (2 : ZMod 167810175293)^((167810175293-1)/41952543823) ≠ 1 :=
      @power_ne_one 167810175293 2 ((167810175293-1)/41952543823) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime41952543823,h41952543823,True.intro⟩

theorem prime209652218003 : Nat.Prime 209652218003 := by
  apply prime_of_checked 209652218003 2 [2,50753,2065417] (by decide +kernel)
  · exact @power_one 209652218003 2 (209652218003-1) [false,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 209652218003)^((209652218003-1)/2) ≠ 1 :=
      @power_ne_one 209652218003 2 ((209652218003-1)/2) [true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h50753 : (2 : ZMod 209652218003)^((209652218003-1)/50753) ≠ 1 :=
      @power_ne_one 209652218003 2 ((209652218003-1)/50753) [false,true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2065417 : (2 : ZMod 209652218003)^((209652218003-1)/2065417) ≠ 1 :=
      @power_ne_one 209652218003 2 ((209652218003-1)/2065417) [false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime50753,h50753,prime2065417,h2065417,True.intro⟩

theorem prime209856886313 : Nat.Prime 209856886313 := by
  apply prime_of_checked 209856886313 3 [2,2,2,26232110789] (by decide +kernel)
  · exact @power_one 209856886313 3 (209856886313-1) [false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 209856886313)^((209856886313-1)/2) ≠ 1 :=
      @power_ne_one 209856886313 3 ((209856886313-1)/2) [false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26232110789 : (3 : ZMod 209856886313)^((209856886313-1)/26232110789) ≠ 1 :=
      @power_ne_one 209856886313 3 ((209856886313-1)/26232110789) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime26232110789,h26232110789,True.intro⟩

theorem prime209868965219 : Nat.Prime 209868965219 := by
  apply prime_of_checked 209868965219 2 [2,11,11,9059,95731] (by decide +kernel)
  · exact @power_one 209868965219 2 (209868965219-1) [false,true,false,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 209868965219)^((209868965219-1)/2) ≠ 1 :=
      @power_ne_one 209868965219 2 ((209868965219-1)/2) [true,false,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 209868965219)^((209868965219-1)/11) ≠ 1 :=
      @power_ne_one 209868965219 2 ((209868965219-1)/11) [false,true,true,false,false,true,true,false,true,true,false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9059 : (2 : ZMod 209868965219)^((209868965219-1)/9059) ≠ 1 :=
      @power_ne_one 209868965219 2 ((209868965219-1)/9059) [false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h95731 : (2 : ZMod 209868965219)^((209868965219-1)/95731) ≠ 1 :=
      @power_ne_one 209868965219 2 ((209868965219-1)/95731) [false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime11,h11,prime9059,h9059,prime95731,h95731,True.intro⟩

theorem prime210810002261 : Nat.Prime 210810002261 := by
  apply prime_of_checked 210810002261 2 [2,2,5,11,13,317,232523] (by decide +kernel)
  · exact @power_one 210810002261 2 (210810002261-1) [false,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 210810002261)^((210810002261-1)/2) ≠ 1 :=
      @power_ne_one 210810002261 2 ((210810002261-1)/2) [false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 210810002261)^((210810002261-1)/5) ≠ 1 :=
      @power_ne_one 210810002261 2 ((210810002261-1)/5) [false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 210810002261)^((210810002261-1)/11) ≠ 1 :=
      @power_ne_one 210810002261 2 ((210810002261-1)/11) [false,false,true,true,true,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 210810002261)^((210810002261-1)/13) ≠ 1 :=
      @power_ne_one 210810002261 2 ((210810002261-1)/13) [false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h317 : (2 : ZMod 210810002261)^((210810002261-1)/317) ≠ 1 :=
      @power_ne_one 210810002261 2 ((210810002261-1)/317) [false,false,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h232523 : (2 : ZMod 210810002261)^((210810002261-1)/232523) ≠ 1 :=
      @power_ne_one 210810002261 2 ((210810002261-1)/232523) [false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime13,h13,prime317,h317,prime232523,h232523,True.intro⟩

theorem prime210943956893 : Nat.Prime 210943956893 := by
  apply prime_of_checked 210943956893 2 [2,2,29,5009,363043] (by decide +kernel)
  · exact @power_one 210943956893 2 (210943956893-1) [false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 210943956893)^((210943956893-1)/2) ≠ 1 :=
      @power_ne_one 210943956893 2 ((210943956893-1)/2) [false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 210943956893)^((210943956893-1)/29) ≠ 1 :=
      @power_ne_one 210943956893 2 ((210943956893-1)/29) [false,false,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5009 : (2 : ZMod 210943956893)^((210943956893-1)/5009) ≠ 1 :=
      @power_ne_one 210943956893 2 ((210943956893-1)/5009) [false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h363043 : (2 : ZMod 210943956893)^((210943956893-1)/363043) ≠ 1 :=
      @power_ne_one 210943956893 2 ((210943956893-1)/363043) [false,false,true,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime29,h29,prime5009,h5009,prime363043,h363043,True.intro⟩

theorem prime243724028699 : Nat.Prime 243724028699 := by
  apply prime_of_checked 243724028699 2 [2,6709,18163961] (by decide +kernel)
  · exact @power_one 243724028699 2 (243724028699-1) [false,true,false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 243724028699)^((243724028699-1)/2) ≠ 1 :=
      @power_ne_one 243724028699 2 ((243724028699-1)/2) [true,false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6709 : (2 : ZMod 243724028699)^((243724028699-1)/6709) ≠ 1 :=
      @power_ne_one 243724028699 2 ((243724028699-1)/6709) [false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18163961 : (2 : ZMod 243724028699)^((243724028699-1)/18163961) ≠ 1 :=
      @power_ne_one 243724028699 2 ((243724028699-1)/18163961) [false,true,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime6709,h6709,prime18163961,h18163961,True.intro⟩

theorem prime282304059419 : Nat.Prime 282304059419 := by
  apply prime_of_checked 282304059419 2 [2,283,5323,93701] (by decide +kernel)
  · exact @power_one 282304059419 2 (282304059419-1) [false,true,false,true,true,false,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 282304059419)^((282304059419-1)/2) ≠ 1 :=
      @power_ne_one 282304059419 2 ((282304059419-1)/2) [true,false,true,true,false,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (2 : ZMod 282304059419)^((282304059419-1)/283) ≠ 1 :=
      @power_ne_one 282304059419 2 ((282304059419-1)/283) [false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5323 : (2 : ZMod 282304059419)^((282304059419-1)/5323) ≠ 1 :=
      @power_ne_one 282304059419 2 ((282304059419-1)/5323) [false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h93701 : (2 : ZMod 282304059419)^((282304059419-1)/93701) ≠ 1 :=
      @power_ne_one 282304059419 2 ((282304059419-1)/93701) [false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime283,h283,prime5323,h5323,prime93701,h93701,True.intro⟩

theorem prime316076563171 : Nat.Prime 316076563171 := by
  apply prime_of_checked 316076563171 3 [2,3,3,5,17,17,2969,4093] (by decide +kernel)
  · exact @power_one 316076563171 3 (316076563171-1) [false,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 316076563171)^((316076563171-1)/2) ≠ 1 :=
      @power_ne_one 316076563171 3 ((316076563171-1)/2) [true,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 316076563171)^((316076563171-1)/3) ≠ 1 :=
      @power_ne_one 316076563171 3 ((316076563171-1)/3) [false,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 316076563171)^((316076563171-1)/5) ≠ 1 :=
      @power_ne_one 316076563171 3 ((316076563171-1)/5) [false,true,false,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 316076563171)^((316076563171-1)/17) ≠ 1 :=
      @power_ne_one 316076563171 3 ((316076563171-1)/17) [false,true,false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2969 : (3 : ZMod 316076563171)^((316076563171-1)/2969) ≠ 1 :=
      @power_ne_one 316076563171 3 ((316076563171-1)/2969) [false,true,false,false,true,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4093 : (3 : ZMod 316076563171)^((316076563171-1)/4093) ≠ 1 :=
      @power_ne_one 316076563171 3 ((316076563171-1)/4093) [false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime17,h17,prime17,h17,prime2969,h2969,prime4093,h4093,True.intro⟩

theorem prime319749186961 : Nat.Prime 319749186961 := by
  apply prime_of_checked 319749186961 11 [2,2,2,2,3,3,3,5,7,21147433] (by decide +kernel)
  · exact @power_one 319749186961 11 (319749186961-1) [false,false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 319749186961)^((319749186961-1)/2) ≠ 1 :=
      @power_ne_one 319749186961 11 ((319749186961-1)/2) [false,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 319749186961)^((319749186961-1)/3) ≠ 1 :=
      @power_ne_one 319749186961 11 ((319749186961-1)/3) [false,false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 319749186961)^((319749186961-1)/5) ≠ 1 :=
      @power_ne_one 319749186961 11 ((319749186961-1)/5) [false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 319749186961)^((319749186961-1)/7) ≠ 1 :=
      @power_ne_one 319749186961 11 ((319749186961-1)/7) [false,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21147433 : (11 : ZMod 319749186961)^((319749186961-1)/21147433) ≠ 1 :=
      @power_ne_one 319749186961 11 ((319749186961-1)/21147433) [false,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime21147433,h21147433,True.intro⟩

end A154258.ThreePrime649529
