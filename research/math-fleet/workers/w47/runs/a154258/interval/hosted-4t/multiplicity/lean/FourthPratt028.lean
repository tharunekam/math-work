import KernelPratt
import FourthPratt001
import FourthPratt027
import FourthPratt002
import FourthPratt003
import FourthPratt016
import FourthPratt007
import FourthPratt006
import FourthPratt023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_14707358423 : Nat.Prime 14707358423 := by
  apply prime_of_checked 14707358423 5 [2,6089,1207699] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 14707358423)^((14707358423-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6089 : (5 : ZMod 14707358423)^((14707358423-1)/6089)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1207699 : (5 : ZMod 14707358423)^((14707358423-1)/1207699)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_6089,h6089,prime_1207699,h1207699,True.intro⟩

theorem prime_2735568666679 : Nat.Prime 2735568666679 := by
  apply prime_of_checked 2735568666679 6 [2,3,31,14707358423] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2735568666679)^((2735568666679-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2735568666679)^((2735568666679-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (6 : ZMod 2735568666679)^((2735568666679-1)/31)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h14707358423 : (6 : ZMod 2735568666679)^((2735568666679-1)/14707358423)≠1 := power_ne_one [false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_31,h31,prime_14707358423,h14707358423,True.intro⟩

theorem prime_631 : Nat.Prime 631 := by
  decide +kernel

theorem prime_1259 : Nat.Prime 1259 := by
  decide +kernel

theorem prime_39411737 : Nat.Prime 39411737 := by
  apply prime_of_checked 39411737 3 [2,2,2,7,13,43,1259] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 39411737)^((39411737-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 39411737)^((39411737-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 39411737)^((39411737-1)/13)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 39411737)^((39411737-1)/43)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1259 : (3 : ZMod 39411737)^((39411737-1)/1259)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_13,h13,prime_43,h43,prime_1259,h1259,True.intro⟩

theorem prime_2735568665171 : Nat.Prime 2735568665171 := by
  apply prime_of_checked 2735568665171 11 [2,5,11,631,39411737] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2735568665171)^((2735568665171-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 2735568665171)^((2735568665171-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 2735568665171)^((2735568665171-1)/11)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h631 : (11 : ZMod 2735568665171)^((2735568665171-1)/631)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39411737 : (11 : ZMod 2735568665171)^((2735568665171-1)/39411737)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_631,h631,prime_39411737,h39411737,True.intro⟩

theorem prime_3911 : Nat.Prime 3911 := by
  decide +kernel

theorem prime_2009921 : Nat.Prime 2009921 := by
  apply prime_of_checked 2009921 3 [2,2,2,2,2,2,5,11,571] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2009921)^((2009921-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2009921)^((2009921-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 2009921)^((2009921-1)/11)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h571 : (3 : ZMod 2009921)^((2009921-1)/571)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_571,h571,True.intro⟩

theorem prime_4019843 : Nat.Prime 4019843 := by
  apply prime_of_checked 4019843 2 [2,2009921] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 4019843)^((4019843-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2009921 : (2 : ZMod 4019843)^((4019843-1)/2009921)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2009921,h2009921,True.intro⟩

theorem prime_2735559439303 : Nat.Prime 2735559439303 := by
  apply prime_of_checked 2735559439303 3 [2,3,29,3911,4019843] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2735559439303)^((2735559439303-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2735559439303)^((2735559439303-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 2735559439303)^((2735559439303-1)/29)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3911 : (3 : ZMod 2735559439303)^((2735559439303-1)/3911)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4019843 : (3 : ZMod 2735559439303)^((2735559439303-1)/4019843)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29,h29,prime_3911,h3911,prime_4019843,h4019843,True.intro⟩

theorem prime_3083 : Nat.Prime 3083 := by
  decide +kernel

theorem prime_54751 : Nat.Prime 54751 := by
  apply prime_of_checked 54751 6 [2,3,5,5,5,73] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 54751)^((54751-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 54751)^((54751-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 54751)^((54751-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (6 : ZMod 54751)^((54751-1)/73)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_5,h5,prime_73,h73,True.intro⟩

theorem prime_2735529578599 : Nat.Prime 2735529578599 := by
  apply prime_of_checked 2735529578599 3 [2,3,37,73,3083,54751] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2735529578599)^((2735529578599-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2735529578599)^((2735529578599-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 2735529578599)^((2735529578599-1)/37)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 2735529578599)^((2735529578599-1)/73)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3083 : (3 : ZMod 2735529578599)^((2735529578599-1)/3083)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h54751 : (3 : ZMod 2735529578599)^((2735529578599-1)/54751)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_37,h37,prime_73,h73,prime_3083,h3083,prime_54751,h54751,True.intro⟩

theorem prime_1051 : Nat.Prime 1051 := by
  decide +kernel

theorem prime_12613 : Nat.Prime 12613 := by
  apply prime_of_checked 12613 2 [2,2,3,1051] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12613)^((12613-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12613)^((12613-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1051 : (2 : ZMod 12613)^((12613-1)/1051)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1051,h1051,True.intro⟩

theorem prime_75679 : Nat.Prime 75679 := by
  apply prime_of_checked 75679 6 [2,3,12613] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 75679)^((75679-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 75679)^((75679-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12613 : (6 : ZMod 75679)^((75679-1)/12613)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_12613,h12613,True.intro⟩

theorem prime_18253 : Nat.Prime 18253 := by
  apply prime_of_checked 18253 5 [2,2,3,3,3,13,13] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 18253)^((18253-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 18253)^((18253-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 18253)^((18253-1)/13)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_13,h13,prime_13,h13,True.intro⟩

theorem prime_109519 : Nat.Prime 109519 := by
  apply prime_of_checked 109519 3 [2,3,18253] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 109519)^((109519-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 109519)^((109519-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18253 : (3 : ZMod 109519)^((109519-1)/18253)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_18253,h18253,True.intro⟩

theorem prime_2735135172331 : Nat.Prime 2735135172331 := by
  apply prime_of_checked 2735135172331 2 [2,3,5,11,75679,109519] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735135172331)^((2735135172331-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2735135172331)^((2735135172331-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2735135172331)^((2735135172331-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2735135172331)^((2735135172331-1)/11)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h75679 : (2 : ZMod 2735135172331)^((2735135172331-1)/75679)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109519 : (2 : ZMod 2735135172331)^((2735135172331-1)/109519)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_11,h11,prime_75679,h75679,prime_109519,h109519,True.intro⟩

theorem prime_26713 : Nat.Prime 26713 := by
  apply prime_of_checked 26713 10 [2,2,2,3,3,7,53] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 26713)^((26713-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 26713)^((26713-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 26713)^((26713-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (10 : ZMod 26713)^((26713-1)/53)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_53,h53,True.intro⟩

theorem prime_2408713347041 : Nat.Prime 2408713347041 := by
  apply prime_of_checked 2408713347041 6 [2,2,2,2,2,5,7,11,13,563,26713] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2408713347041)^((2408713347041-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2408713347041)^((2408713347041-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 2408713347041)^((2408713347041-1)/7)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 2408713347041)^((2408713347041-1)/11)≠1 := power_ne_one [false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 2408713347041)^((2408713347041-1)/13)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (6 : ZMod 2408713347041)^((2408713347041-1)/563)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h26713 : (6 : ZMod 2408713347041)^((2408713347041-1)/26713)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_11,h11,prime_13,h13,prime_563,h563,prime_26713,h26713,True.intro⟩

theorem prime_30271 : Nat.Prime 30271 := by
  apply prime_of_checked 30271 3 [2,3,5,1009] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 30271)^((30271-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 30271)^((30271-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 30271)^((30271-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1009 : (3 : ZMod 30271)^((30271-1)/1009)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_1009,h1009,True.intro⟩

theorem prime_88807 : Nat.Prime 88807 := by
  apply prime_of_checked 88807 5 [2,3,19,19,41] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 88807)^((88807-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 88807)^((88807-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 88807)^((88807-1)/19)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 88807)^((88807-1)/41)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_19,h19,prime_19,h19,prime_41,h41,True.intro⟩

theorem prime_43012427153 : Nat.Prime 43012427153 := by
  apply prime_of_checked 43012427153 3 [2,2,2,2,30271,88807] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 43012427153)^((43012427153-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h30271 : (3 : ZMod 43012427153)^((43012427153-1)/30271)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h88807 : (3 : ZMod 43012427153)^((43012427153-1)/88807)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_30271,h30271,prime_88807,h88807,True.intro⟩

theorem prime_2408695920569 : Nat.Prime 2408695920569 := by
  apply prime_of_checked 2408695920569 3 [2,2,2,7,43012427153] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2408695920569)^((2408695920569-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2408695920569)^((2408695920569-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43012427153 : (3 : ZMod 2408695920569)^((2408695920569-1)/43012427153)≠1 := power_ne_one [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_43012427153,h43012427153,True.intro⟩

theorem prime_1423 : Nat.Prime 1423 := by
  decide +kernel

theorem prime_17077 : Nat.Prime 17077 := by
  apply prime_of_checked 17077 2 [2,2,3,1423] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 17077)^((17077-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 17077)^((17077-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1423 : (2 : ZMod 17077)^((17077-1)/1423)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1423,h1423,True.intro⟩

theorem prime_2629859 : Nat.Prime 2629859 := by
  apply prime_of_checked 2629859 2 [2,7,11,17077] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2629859)^((2629859-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2629859)^((2629859-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2629859)^((2629859-1)/11)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17077 : (2 : ZMod 2629859)^((2629859-1)/17077)≠1 := power_ne_one [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_11,h11,prime_17077,h17077,True.intro⟩

theorem prime_21038873 : Nat.Prime 21038873 := by
  apply prime_of_checked 21038873 3 [2,2,2,2629859] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 21038873)^((21038873-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2629859 : (3 : ZMod 21038873)^((21038873-1)/2629859)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2629859,h2629859,True.intro⟩

theorem prime_2945442221 : Nat.Prime 2945442221 := by
  apply prime_of_checked 2945442221 3 [2,2,5,7,21038873] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2945442221)^((2945442221-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2945442221)^((2945442221-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true,true,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2945442221)^((2945442221-1)/7)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h21038873 : (3 : ZMod 2945442221)^((2945442221-1)/21038873)≠1 := power_ne_one [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_21038873,h21038873,True.intro⟩

theorem prime_2144281936889 : Nat.Prime 2144281936889 := by
  apply prime_of_checked 2144281936889 6 [2,2,2,7,13,2945442221] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2144281936889)^((2144281936889-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 2144281936889)^((2144281936889-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 2144281936889)^((2144281936889-1)/13)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,true,true,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2945442221 : (6 : ZMod 2144281936889)^((2144281936889-1)/2945442221)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_13,h13,prime_2945442221,h2945442221,True.intro⟩

theorem prime_9923 : Nat.Prime 9923 := by
  decide +kernel

theorem prime_59539 : Nat.Prime 59539 := by
  apply prime_of_checked 59539 2 [2,3,9923] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 59539)^((59539-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 59539)^((59539-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9923 : (2 : ZMod 59539)^((59539-1)/9923)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_9923,h9923,True.intro⟩

theorem prime_2043278097247 : Nat.Prime 2043278097247 := by
  apply prime_of_checked 2043278097247 5 [2,3,3,37,227,227,59539] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2043278097247)^((2043278097247-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2043278097247)^((2043278097247-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 2043278097247)^((2043278097247-1)/37)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (5 : ZMod 2043278097247)^((2043278097247-1)/227)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59539 : (5 : ZMod 2043278097247)^((2043278097247-1)/59539)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_37,h37,prime_227,h227,prime_227,h227,prime_59539,h59539,True.intro⟩

theorem prime_23741 : Nat.Prime 23741 := by
  apply prime_of_checked 23741 2 [2,2,5,1187] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 23741)^((23741-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 23741)^((23741-1)/5)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1187 : (2 : ZMod 23741)^((23741-1)/1187)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_1187,h1187,True.intro⟩

theorem prime_189929 : Nat.Prime 189929 := by
  apply prime_of_checked 189929 3 [2,2,2,23741] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 189929)^((189929-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23741 : (3 : ZMod 189929)^((189929-1)/23741)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_23741,h23741,True.intro⟩

theorem prime_2767 : Nat.Prime 2767 := by
  decide +kernel

end A154258.FourthWindowPrimes
