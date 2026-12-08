import Mathlib
import ThreePrime428339C5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime40351 : Nat.Prime 40351 := by
  apply prime_of_checked 40351 3 [2,3,5,5,269] (by decide +kernel)
  · exact @power_one 40351 3 (40351-1) [false,true,true,true,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 40351)^((40351-1)/2) ≠ 1 :=
      @power_ne_one 40351 3 ((40351-1)/2) [true,true,true,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 40351)^((40351-1)/3) ≠ 1 :=
      @power_ne_one 40351 3 ((40351-1)/3) [false,true,false,true,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 40351)^((40351-1)/5) ≠ 1 :=
      @power_ne_one 40351 3 ((40351-1)/5) [false,true,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h269 : (3 : ZMod 40351)^((40351-1)/269) ≠ 1 :=
      @power_ne_one 40351 3 ((40351-1)/269) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime269,h269,True.intro⟩

theorem prime41143 : Nat.Prime 41143 := by
  apply prime_of_checked 41143 3 [2,3,6857] (by decide +kernel)
  · exact @power_one 41143 3 (41143-1) [false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 41143)^((41143-1)/2) ≠ 1 :=
      @power_ne_one 41143 3 ((41143-1)/2) [true,true,false,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 41143)^((41143-1)/3) ≠ 1 :=
      @power_ne_one 41143 3 ((41143-1)/3) [false,true,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6857 : (3 : ZMod 41143)^((41143-1)/6857) ≠ 1 :=
      @power_ne_one 41143 3 ((41143-1)/6857) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime6857,h6857,True.intro⟩

theorem prime41539 : Nat.Prime 41539 := by
  apply prime_of_checked 41539 3 [2,3,7,23,43] (by decide +kernel)
  · exact @power_one 41539 3 (41539-1) [false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 41539)^((41539-1)/2) ≠ 1 :=
      @power_ne_one 41539 3 ((41539-1)/2) [true,false,false,false,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 41539)^((41539-1)/3) ≠ 1 :=
      @power_ne_one 41539 3 ((41539-1)/3) [false,true,true,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 41539)^((41539-1)/7) ≠ 1 :=
      @power_ne_one 41539 3 ((41539-1)/7) [false,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 41539)^((41539-1)/23) ≠ 1 :=
      @power_ne_one 41539 3 ((41539-1)/23) [false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 41539)^((41539-1)/43) ≠ 1 :=
      @power_ne_one 41539 3 ((41539-1)/43) [false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime43,h43,True.intro⟩

theorem prime41969 : Nat.Prime 41969 := by
  apply prime_of_checked 41969 3 [2,2,2,2,43,61] (by decide +kernel)
  · exact @power_one 41969 3 (41969-1) [false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 41969)^((41969-1)/2) ≠ 1 :=
      @power_ne_one 41969 3 ((41969-1)/2) [false,false,false,true,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 41969)^((41969-1)/43) ≠ 1 :=
      @power_ne_one 41969 3 ((41969-1)/43) [false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 41969)^((41969-1)/61) ≠ 1 :=
      @power_ne_one 41969 3 ((41969-1)/61) [false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime43,h43,prime61,h61,True.intro⟩

theorem prime42013 : Nat.Prime 42013 := by
  apply prime_of_checked 42013 6 [2,2,3,3,3,389] (by decide +kernel)
  · exact @power_one 42013 6 (42013-1) [false,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 42013)^((42013-1)/2) ≠ 1 :=
      @power_ne_one 42013 6 ((42013-1)/2) [false,true,true,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 42013)^((42013-1)/3) ≠ 1 :=
      @power_ne_one 42013 6 ((42013-1)/3) [false,false,true,false,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h389 : (6 : ZMod 42013)^((42013-1)/389) ≠ 1 :=
      @power_ne_one 42013 6 ((42013-1)/389) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime389,h389,True.intro⟩

theorem prime42181 : Nat.Prime 42181 := by
  apply prime_of_checked 42181 10 [2,2,3,5,19,37] (by decide +kernel)
  · exact @power_one 42181 10 (42181-1) [false,false,true,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 42181)^((42181-1)/2) ≠ 1 :=
      @power_ne_one 42181 10 ((42181-1)/2) [false,true,false,false,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 42181)^((42181-1)/3) ≠ 1 :=
      @power_ne_one 42181 10 ((42181-1)/3) [false,false,true,true,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 42181)^((42181-1)/5) ≠ 1 :=
      @power_ne_one 42181 10 ((42181-1)/5) [false,false,true,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (10 : ZMod 42181)^((42181-1)/19) ≠ 1 :=
      @power_ne_one 42181 10 ((42181-1)/19) [false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (10 : ZMod 42181)^((42181-1)/37) ≠ 1 :=
      @power_ne_one 42181 10 ((42181-1)/37) [false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime19,h19,prime37,h37,True.intro⟩

theorem prime42839 : Nat.Prime 42839 := by
  apply prime_of_checked 42839 11 [2,21419] (by decide +kernel)
  · exact @power_one 42839 11 (42839-1) [false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 42839)^((42839-1)/2) ≠ 1 :=
      @power_ne_one 42839 11 ((42839-1)/2) [true,true,false,true,false,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21419 : (11 : ZMod 42839)^((42839-1)/21419) ≠ 1 :=
      @power_ne_one 42839 11 ((42839-1)/21419) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime21419,h21419,True.intro⟩

theorem prime47819 : Nat.Prime 47819 := by
  apply prime_of_checked 47819 2 [2,23909] (by decide +kernel)
  · exact @power_one 47819 2 (47819-1) [false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 47819)^((47819-1)/2) ≠ 1 :=
      @power_ne_one 47819 2 ((47819-1)/2) [true,false,true,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23909 : (2 : ZMod 47819)^((47819-1)/23909) ≠ 1 :=
      @power_ne_one 47819 2 ((47819-1)/23909) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23909,h23909,True.intro⟩

theorem prime54403 : Nat.Prime 54403 := by
  apply prime_of_checked 54403 2 [2,3,9067] (by decide +kernel)
  · exact @power_one 54403 2 (54403-1) [false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 54403)^((54403-1)/2) ≠ 1 :=
      @power_ne_one 54403 2 ((54403-1)/2) [true,false,false,false,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 54403)^((54403-1)/3) ≠ 1 :=
      @power_ne_one 54403 2 ((54403-1)/3) [false,true,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9067 : (2 : ZMod 54403)^((54403-1)/9067) ≠ 1 :=
      @power_ne_one 54403 2 ((54403-1)/9067) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime9067,h9067,True.intro⟩

theorem prime56101 : Nat.Prime 56101 := by
  apply prime_of_checked 56101 7 [2,2,3,5,5,11,17] (by decide +kernel)
  · exact @power_one 56101 7 (56101-1) [false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 56101)^((56101-1)/2) ≠ 1 :=
      @power_ne_one 56101 7 ((56101-1)/2) [false,true,false,false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 56101)^((56101-1)/3) ≠ 1 :=
      @power_ne_one 56101 7 ((56101-1)/3) [false,false,true,true,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 56101)^((56101-1)/5) ≠ 1 :=
      @power_ne_one 56101 7 ((56101-1)/5) [false,false,true,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 56101)^((56101-1)/11) ≠ 1 :=
      @power_ne_one 56101 7 ((56101-1)/11) [false,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 56101)^((56101-1)/17) ≠ 1 :=
      @power_ne_one 56101 7 ((56101-1)/17) [false,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime11,h11,prime17,h17,True.intro⟩

theorem prime56857 : Nat.Prime 56857 := by
  apply prime_of_checked 56857 7 [2,2,2,3,23,103] (by decide +kernel)
  · exact @power_one 56857 7 (56857-1) [false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 56857)^((56857-1)/2) ≠ 1 :=
      @power_ne_one 56857 7 ((56857-1)/2) [false,false,true,true,false,false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 56857)^((56857-1)/3) ≠ 1 :=
      @power_ne_one 56857 7 ((56857-1)/3) [false,false,false,true,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 56857)^((56857-1)/23) ≠ 1 :=
      @power_ne_one 56857 7 ((56857-1)/23) [false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (7 : ZMod 56857)^((56857-1)/103) ≠ 1 :=
      @power_ne_one 56857 7 ((56857-1)/103) [false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime23,h23,prime103,h103,True.intro⟩

theorem prime60647 : Nat.Prime 60647 := by
  apply prime_of_checked 60647 5 [2,30323] (by decide +kernel)
  · exact @power_one 60647 5 (60647-1) [false,true,true,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 60647)^((60647-1)/2) ≠ 1 :=
      @power_ne_one 60647 5 ((60647-1)/2) [true,true,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h30323 : (5 : ZMod 60647)^((60647-1)/30323) ≠ 1 :=
      @power_ne_one 60647 5 ((60647-1)/30323) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime30323,h30323,True.intro⟩

theorem prime61717 : Nat.Prime 61717 := by
  apply prime_of_checked 61717 2 [2,2,3,37,139] (by decide +kernel)
  · exact @power_one 61717 2 (61717-1) [false,false,true,false,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 61717)^((61717-1)/2) ≠ 1 :=
      @power_ne_one 61717 2 ((61717-1)/2) [false,true,false,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 61717)^((61717-1)/3) ≠ 1 :=
      @power_ne_one 61717 2 ((61717-1)/3) [false,false,true,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 61717)^((61717-1)/37) ≠ 1 :=
      @power_ne_one 61717 2 ((61717-1)/37) [false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (2 : ZMod 61717)^((61717-1)/139) ≠ 1 :=
      @power_ne_one 61717 2 ((61717-1)/139) [false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime37,h37,prime139,h139,True.intro⟩

theorem prime75767 : Nat.Prime 75767 := by
  apply prime_of_checked 75767 5 [2,43,881] (by decide +kernel)
  · exact @power_one 75767 5 (75767-1) [false,true,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 75767)^((75767-1)/2) ≠ 1 :=
      @power_ne_one 75767 5 ((75767-1)/2) [true,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 75767)^((75767-1)/43) ≠ 1 :=
      @power_ne_one 75767 5 ((75767-1)/43) [false,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h881 : (5 : ZMod 75767)^((75767-1)/881) ≠ 1 :=
      @power_ne_one 75767 5 ((75767-1)/881) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime43,h43,prime881,h881,True.intro⟩

theorem prime79259 : Nat.Prime 79259 := by
  apply prime_of_checked 79259 2 [2,23,1723] (by decide +kernel)
  · exact @power_one 79259 2 (79259-1) [false,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 79259)^((79259-1)/2) ≠ 1 :=
      @power_ne_one 79259 2 ((79259-1)/2) [true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 79259)^((79259-1)/23) ≠ 1 :=
      @power_ne_one 79259 2 ((79259-1)/23) [false,true,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1723 : (2 : ZMod 79259)^((79259-1)/1723) ≠ 1 :=
      @power_ne_one 79259 2 ((79259-1)/1723) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime1723,h1723,True.intro⟩

theorem prime89393 : Nat.Prime 89393 := by
  apply prime_of_checked 89393 3 [2,2,2,2,37,151] (by decide +kernel)
  · exact @power_one 89393 3 (89393-1) [false,false,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 89393)^((89393-1)/2) ≠ 1 :=
      @power_ne_one 89393 3 ((89393-1)/2) [false,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 89393)^((89393-1)/37) ≠ 1 :=
      @power_ne_one 89393 3 ((89393-1)/37) [false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 89393)^((89393-1)/151) ≠ 1 :=
      @power_ne_one 89393 3 ((89393-1)/151) [false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime37,h37,prime151,h151,True.intro⟩

theorem prime91193 : Nat.Prime 91193 := by
  apply prime_of_checked 91193 3 [2,2,2,11399] (by decide +kernel)
  · exact @power_one 91193 3 (91193-1) [false,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 91193)^((91193-1)/2) ≠ 1 :=
      @power_ne_one 91193 3 ((91193-1)/2) [false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11399 : (3 : ZMod 91193)^((91193-1)/11399) ≠ 1 :=
      @power_ne_one 91193 3 ((91193-1)/11399) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11399,h11399,True.intro⟩

theorem prime94219 : Nat.Prime 94219 := by
  apply prime_of_checked 94219 3 [2,3,41,383] (by decide +kernel)
  · exact @power_one 94219 3 (94219-1) [false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 94219)^((94219-1)/2) ≠ 1 :=
      @power_ne_one 94219 3 ((94219-1)/2) [true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 94219)^((94219-1)/3) ≠ 1 :=
      @power_ne_one 94219 3 ((94219-1)/3) [false,true,true,true,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 94219)^((94219-1)/41) ≠ 1 :=
      @power_ne_one 94219 3 ((94219-1)/41) [false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h383 : (3 : ZMod 94219)^((94219-1)/383) ≠ 1 :=
      @power_ne_one 94219 3 ((94219-1)/383) [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime41,h41,prime383,h383,True.intro⟩

theorem prime101489 : Nat.Prime 101489 := by
  apply prime_of_checked 101489 3 [2,2,2,2,6343] (by decide +kernel)
  · exact @power_one 101489 3 (101489-1) [false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 101489)^((101489-1)/2) ≠ 1 :=
      @power_ne_one 101489 3 ((101489-1)/2) [false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6343 : (3 : ZMod 101489)^((101489-1)/6343) ≠ 1 :=
      @power_ne_one 101489 3 ((101489-1)/6343) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime6343,h6343,True.intro⟩

theorem prime104677 : Nat.Prime 104677 := by
  apply prime_of_checked 104677 2 [2,2,3,11,13,61] (by decide +kernel)
  · exact @power_one 104677 2 (104677-1) [false,false,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 104677)^((104677-1)/2) ≠ 1 :=
      @power_ne_one 104677 2 ((104677-1)/2) [false,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 104677)^((104677-1)/3) ≠ 1 :=
      @power_ne_one 104677 2 ((104677-1)/3) [false,false,true,true,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 104677)^((104677-1)/11) ≠ 1 :=
      @power_ne_one 104677 2 ((104677-1)/11) [false,false,true,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 104677)^((104677-1)/13) ≠ 1 :=
      @power_ne_one 104677 2 ((104677-1)/13) [false,false,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 104677)^((104677-1)/61) ≠ 1 :=
      @power_ne_one 104677 2 ((104677-1)/61) [false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime13,h13,prime61,h61,True.intro⟩

theorem prime105967 : Nat.Prime 105967 := by
  apply prime_of_checked 105967 3 [2,3,3,7,29,29] (by decide +kernel)
  · exact @power_one 105967 3 (105967-1) [false,true,true,true,false,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 105967)^((105967-1)/2) ≠ 1 :=
      @power_ne_one 105967 3 ((105967-1)/2) [true,true,true,false,true,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 105967)^((105967-1)/3) ≠ 1 :=
      @power_ne_one 105967 3 ((105967-1)/3) [false,true,false,true,true,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 105967)^((105967-1)/7) ≠ 1 :=
      @power_ne_one 105967 3 ((105967-1)/7) [false,true,false,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 105967)^((105967-1)/29) ≠ 1 :=
      @power_ne_one 105967 3 ((105967-1)/29) [false,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime29,h29,prime29,h29,True.intro⟩

theorem prime110609 : Nat.Prime 110609 := by
  apply prime_of_checked 110609 3 [2,2,2,2,31,223] (by decide +kernel)
  · exact @power_one 110609 3 (110609-1) [false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 110609)^((110609-1)/2) ≠ 1 :=
      @power_ne_one 110609 3 ((110609-1)/2) [false,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 110609)^((110609-1)/31) ≠ 1 :=
      @power_ne_one 110609 3 ((110609-1)/31) [false,false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h223 : (3 : ZMod 110609)^((110609-1)/223) ≠ 1 :=
      @power_ne_one 110609 3 ((110609-1)/223) [false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime31,h31,prime223,h223,True.intro⟩

theorem prime116593 : Nat.Prime 116593 := by
  apply prime_of_checked 116593 10 [2,2,2,2,3,7,347] (by decide +kernel)
  · exact @power_one 116593 10 (116593-1) [false,false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 116593)^((116593-1)/2) ≠ 1 :=
      @power_ne_one 116593 10 ((116593-1)/2) [false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 116593)^((116593-1)/3) ≠ 1 :=
      @power_ne_one 116593 10 ((116593-1)/3) [false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 116593)^((116593-1)/7) ≠ 1 :=
      @power_ne_one 116593 10 ((116593-1)/7) [false,false,false,false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (10 : ZMod 116593)^((116593-1)/347) ≠ 1 :=
      @power_ne_one 116593 10 ((116593-1)/347) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime347,h347,True.intro⟩

theorem prime139367 : Nat.Prime 139367 := by
  apply prime_of_checked 139367 5 [2,17,4099] (by decide +kernel)
  · exact @power_one 139367 5 (139367-1) [false,true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 139367)^((139367-1)/2) ≠ 1 :=
      @power_ne_one 139367 5 ((139367-1)/2) [true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 139367)^((139367-1)/17) ≠ 1 :=
      @power_ne_one 139367 5 ((139367-1)/17) [false,true,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4099 : (5 : ZMod 139367)^((139367-1)/4099) ≠ 1 :=
      @power_ne_one 139367 5 ((139367-1)/4099) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime4099,h4099,True.intro⟩

theorem prime142123 : Nat.Prime 142123 := by
  apply prime_of_checked 142123 2 [2,3,23687] (by decide +kernel)
  · exact @power_one 142123 2 (142123-1) [false,true,false,true,false,true,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 142123)^((142123-1)/2) ≠ 1 :=
      @power_ne_one 142123 2 ((142123-1)/2) [true,false,true,false,true,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 142123)^((142123-1)/3) ≠ 1 :=
      @power_ne_one 142123 2 ((142123-1)/3) [false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23687 : (2 : ZMod 142123)^((142123-1)/23687) ≠ 1 :=
      @power_ne_one 142123 2 ((142123-1)/23687) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23687,h23687,True.intro⟩

theorem prime143509 : Nat.Prime 143509 := by
  apply prime_of_checked 143509 2 [2,2,3,11959] (by decide +kernel)
  · exact @power_one 143509 2 (143509-1) [false,false,true,false,true,false,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 143509)^((143509-1)/2) ≠ 1 :=
      @power_ne_one 143509 2 ((143509-1)/2) [false,true,false,true,false,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 143509)^((143509-1)/3) ≠ 1 :=
      @power_ne_one 143509 2 ((143509-1)/3) [false,false,true,true,true,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11959 : (2 : ZMod 143509)^((143509-1)/11959) ≠ 1 :=
      @power_ne_one 143509 2 ((143509-1)/11959) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11959,h11959,True.intro⟩

theorem prime144161 : Nat.Prime 144161 := by
  apply prime_of_checked 144161 3 [2,2,2,2,2,5,17,53] (by decide +kernel)
  · exact @power_one 144161 3 (144161-1) [false,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 144161)^((144161-1)/2) ≠ 1 :=
      @power_ne_one 144161 3 ((144161-1)/2) [false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 144161)^((144161-1)/5) ≠ 1 :=
      @power_ne_one 144161 3 ((144161-1)/5) [false,false,false,false,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 144161)^((144161-1)/17) ≠ 1 :=
      @power_ne_one 144161 3 ((144161-1)/17) [false,false,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 144161)^((144161-1)/53) ≠ 1 :=
      @power_ne_one 144161 3 ((144161-1)/53) [false,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime17,h17,prime53,h53,True.intro⟩

theorem prime149161 : Nat.Prime 149161 := by
  apply prime_of_checked 149161 17 [2,2,2,3,5,11,113] (by decide +kernel)
  · exact @power_one 149161 17 (149161-1) [false,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 149161)^((149161-1)/2) ≠ 1 :=
      @power_ne_one 149161 17 ((149161-1)/2) [false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 149161)^((149161-1)/3) ≠ 1 :=
      @power_ne_one 149161 17 ((149161-1)/3) [false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 149161)^((149161-1)/5) ≠ 1 :=
      @power_ne_one 149161 17 ((149161-1)/5) [false,false,false,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (17 : ZMod 149161)^((149161-1)/11) ≠ 1 :=
      @power_ne_one 149161 17 ((149161-1)/11) [false,false,false,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (17 : ZMod 149161)^((149161-1)/113) ≠ 1 :=
      @power_ne_one 149161 17 ((149161-1)/113) [false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime113,h113,True.intro⟩

theorem prime153841 : Nat.Prime 153841 := by
  apply prime_of_checked 153841 11 [2,2,2,2,3,5,641] (by decide +kernel)
  · exact @power_one 153841 11 (153841-1) [false,false,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 153841)^((153841-1)/2) ≠ 1 :=
      @power_ne_one 153841 11 ((153841-1)/2) [false,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 153841)^((153841-1)/3) ≠ 1 :=
      @power_ne_one 153841 11 ((153841-1)/3) [false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 153841)^((153841-1)/5) ≠ 1 :=
      @power_ne_one 153841 11 ((153841-1)/5) [false,false,false,false,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h641 : (11 : ZMod 153841)^((153841-1)/641) ≠ 1 :=
      @power_ne_one 153841 11 ((153841-1)/641) [false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime641,h641,True.intro⟩

theorem prime178613 : Nat.Prime 178613 := by
  apply prime_of_checked 178613 3 [2,2,7,6379] (by decide +kernel)
  · exact @power_one 178613 3 (178613-1) [false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 178613)^((178613-1)/2) ≠ 1 :=
      @power_ne_one 178613 3 ((178613-1)/2) [false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 178613)^((178613-1)/7) ≠ 1 :=
      @power_ne_one 178613 3 ((178613-1)/7) [false,false,true,true,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6379 : (3 : ZMod 178613)^((178613-1)/6379) ≠ 1 :=
      @power_ne_one 178613 3 ((178613-1)/6379) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime6379,h6379,True.intro⟩

theorem prime188281 : Nat.Prime 188281 := by
  apply prime_of_checked 188281 17 [2,2,2,3,3,5,523] (by decide +kernel)
  · exact @power_one 188281 17 (188281-1) [false,false,false,true,true,true,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 188281)^((188281-1)/2) ≠ 1 :=
      @power_ne_one 188281 17 ((188281-1)/2) [false,false,true,true,true,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 188281)^((188281-1)/3) ≠ 1 :=
      @power_ne_one 188281 17 ((188281-1)/3) [false,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 188281)^((188281-1)/5) ≠ 1 :=
      @power_ne_one 188281 17 ((188281-1)/5) [false,false,false,true,true,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h523 : (17 : ZMod 188281)^((188281-1)/523) ≠ 1 :=
      @power_ne_one 188281 17 ((188281-1)/523) [false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime523,h523,True.intro⟩

theorem prime190579 : Nat.Prime 190579 := by
  apply prime_of_checked 190579 2 [2,3,23,1381] (by decide +kernel)
  · exact @power_one 190579 2 (190579-1) [false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 190579)^((190579-1)/2) ≠ 1 :=
      @power_ne_one 190579 2 ((190579-1)/2) [true,false,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 190579)^((190579-1)/3) ≠ 1 :=
      @power_ne_one 190579 2 ((190579-1)/3) [false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 190579)^((190579-1)/23) ≠ 1 :=
      @power_ne_one 190579 2 ((190579-1)/23) [false,true,true,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1381 : (2 : ZMod 190579)^((190579-1)/1381) ≠ 1 :=
      @power_ne_one 190579 2 ((190579-1)/1381) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23,h23,prime1381,h1381,True.intro⟩

theorem prime210659 : Nat.Prime 210659 := by
  apply prime_of_checked 210659 2 [2,7,41,367] (by decide +kernel)
  · exact @power_one 210659 2 (210659-1) [false,true,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 210659)^((210659-1)/2) ≠ 1 :=
      @power_ne_one 210659 2 ((210659-1)/2) [true,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 210659)^((210659-1)/7) ≠ 1 :=
      @power_ne_one 210659 2 ((210659-1)/7) [false,true,true,true,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 210659)^((210659-1)/41) ≠ 1 :=
      @power_ne_one 210659 2 ((210659-1)/41) [false,true,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h367 : (2 : ZMod 210659)^((210659-1)/367) ≠ 1 :=
      @power_ne_one 210659 2 ((210659-1)/367) [false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime41,h41,prime367,h367,True.intro⟩

theorem prime214667 : Nat.Prime 214667 := by
  apply prime_of_checked 214667 2 [2,181,593] (by decide +kernel)
  · exact @power_one 214667 2 (214667-1) [false,true,false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 214667)^((214667-1)/2) ≠ 1 :=
      @power_ne_one 214667 2 ((214667-1)/2) [true,false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (2 : ZMod 214667)^((214667-1)/181) ≠ 1 :=
      @power_ne_one 214667 2 ((214667-1)/181) [false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h593 : (2 : ZMod 214667)^((214667-1)/593) ≠ 1 :=
      @power_ne_one 214667 2 ((214667-1)/593) [false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime181,h181,prime593,h593,True.intro⟩

theorem prime218287 : Nat.Prime 218287 := by
  apply prime_of_checked 218287 5 [2,3,3,67,181] (by decide +kernel)
  · exact @power_one 218287 5 (218287-1) [false,true,true,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 218287)^((218287-1)/2) ≠ 1 :=
      @power_ne_one 218287 5 ((218287-1)/2) [true,true,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 218287)^((218287-1)/3) ≠ 1 :=
      @power_ne_one 218287 5 ((218287-1)/3) [false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 218287)^((218287-1)/67) ≠ 1 :=
      @power_ne_one 218287 5 ((218287-1)/67) [false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (5 : ZMod 218287)^((218287-1)/181) ≠ 1 :=
      @power_ne_one 218287 5 ((218287-1)/181) [false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime67,h67,prime181,h181,True.intro⟩

theorem prime242989 : Nat.Prime 242989 := by
  apply prime_of_checked 242989 2 [2,2,3,20249] (by decide +kernel)
  · exact @power_one 242989 2 (242989-1) [false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 242989)^((242989-1)/2) ≠ 1 :=
      @power_ne_one 242989 2 ((242989-1)/2) [false,true,true,false,true,false,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 242989)^((242989-1)/3) ≠ 1 :=
      @power_ne_one 242989 2 ((242989-1)/3) [false,false,true,false,false,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20249 : (2 : ZMod 242989)^((242989-1)/20249) ≠ 1 :=
      @power_ne_one 242989 2 ((242989-1)/20249) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime20249,h20249,True.intro⟩

theorem prime246271 : Nat.Prime 246271 := by
  apply prime_of_checked 246271 3 [2,3,5,8209] (by decide +kernel)
  · exact @power_one 246271 3 (246271-1) [false,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 246271)^((246271-1)/2) ≠ 1 :=
      @power_ne_one 246271 3 ((246271-1)/2) [true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 246271)^((246271-1)/3) ≠ 1 :=
      @power_ne_one 246271 3 ((246271-1)/3) [false,true,false,true,false,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 246271)^((246271-1)/5) ≠ 1 :=
      @power_ne_one 246271 3 ((246271-1)/5) [false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8209 : (3 : ZMod 246271)^((246271-1)/8209) ≠ 1 :=
      @power_ne_one 246271 3 ((246271-1)/8209) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime8209,h8209,True.intro⟩

theorem prime249521 : Nat.Prime 249521 := by
  apply prime_of_checked 249521 3 [2,2,2,2,5,3119] (by decide +kernel)
  · exact @power_one 249521 3 (249521-1) [false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 249521)^((249521-1)/2) ≠ 1 :=
      @power_ne_one 249521 3 ((249521-1)/2) [false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 249521)^((249521-1)/5) ≠ 1 :=
      @power_ne_one 249521 3 ((249521-1)/5) [false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3119 : (3 : ZMod 249521)^((249521-1)/3119) ≠ 1 :=
      @power_ne_one 249521 3 ((249521-1)/3119) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime3119,h3119,True.intro⟩

theorem prime256661 : Nat.Prime 256661 := by
  apply prime_of_checked 256661 2 [2,2,5,41,313] (by decide +kernel)
  · exact @power_one 256661 2 (256661-1) [false,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 256661)^((256661-1)/2) ≠ 1 :=
      @power_ne_one 256661 2 ((256661-1)/2) [false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 256661)^((256661-1)/5) ≠ 1 :=
      @power_ne_one 256661 2 ((256661-1)/5) [false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 256661)^((256661-1)/41) ≠ 1 :=
      @power_ne_one 256661 2 ((256661-1)/41) [false,false,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h313 : (2 : ZMod 256661)^((256661-1)/313) ≠ 1 :=
      @power_ne_one 256661 2 ((256661-1)/313) [false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime41,h41,prime313,h313,True.intro⟩

theorem prime262901 : Nat.Prime 262901 := by
  apply prime_of_checked 262901 2 [2,2,5,5,11,239] (by decide +kernel)
  · exact @power_one 262901 2 (262901-1) [false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 262901)^((262901-1)/2) ≠ 1 :=
      @power_ne_one 262901 2 ((262901-1)/2) [false,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 262901)^((262901-1)/5) ≠ 1 :=
      @power_ne_one 262901 2 ((262901-1)/5) [false,false,true,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 262901)^((262901-1)/11) ≠ 1 :=
      @power_ne_one 262901 2 ((262901-1)/11) [false,false,true,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 262901)^((262901-1)/239) ≠ 1 :=
      @power_ne_one 262901 2 ((262901-1)/239) [false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime11,h11,prime239,h239,True.intro⟩

end A154258.ThreePrime428339
