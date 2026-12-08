import KernelPratt
import FourthPratt001
import FourthPratt013
import FourthPratt051
import FourthPratt006
import FourthPratt020
import FourthPratt002
import FourthPratt011
import FourthPratt039
import FourthPratt028
import FourthPratt026
import FourthPratt005
import FourthPratt003
import FourthPratt022
import FourthPratt017
import FourthPratt009
import FourthPratt018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_935321237 : Nat.Prime 935321237 := by
  apply prime_of_checked 935321237 2 [2,2,383,610523] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 935321237)^((935321237-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h383 : (2 : ZMod 935321237)^((935321237-1)/383)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h610523 : (2 : ZMod 935321237)^((935321237-1)/610523)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_383,h383,prime_610523,h610523,True.intro⟩

theorem prime_2987416030979 : Nat.Prime 2987416030979 := by
  apply prime_of_checked 2987416030979 2 [2,1597,935321237] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2987416030979)^((2987416030979-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1597 : (2 : ZMod 2987416030979)^((2987416030979-1)/1597)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h935321237 : (2 : ZMod 2987416030979)^((2987416030979-1)/935321237)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1597,h1597,prime_935321237,h935321237,True.intro⟩

theorem prime_45821 : Nat.Prime 45821 := by
  apply prime_of_checked 45821 2 [2,2,5,29,79] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 45821)^((45821-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 45821)^((45821-1)/5)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 45821)^((45821-1)/29)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 45821)^((45821-1)/79)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_29,h29,prime_79,h79,True.intro⟩

theorem prime_824779 : Nat.Prime 824779 := by
  apply prime_of_checked 824779 2 [2,3,3,45821] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 824779)^((824779-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 824779)^((824779-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45821 : (2 : ZMod 824779)^((824779-1)/45821)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_45821,h45821,True.intro⟩

theorem prime_8247791 : Nat.Prime 8247791 := by
  apply prime_of_checked 8247791 13 [2,5,824779] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 8247791)^((8247791-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 8247791)^((8247791-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h824779 : (13 : ZMod 8247791)^((8247791-1)/824779)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_824779,h824779,True.intro⟩

theorem prime_461876297 : Nat.Prime 461876297 := by
  apply prime_of_checked 461876297 3 [2,2,2,7,8247791] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 461876297)^((461876297-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 461876297)^((461876297-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8247791 : (3 : ZMod 461876297)^((461876297-1)/8247791)≠1 := power_ne_one [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_8247791,h8247791,True.intro⟩

theorem prime_135791631319 : Nat.Prime 135791631319 := by
  apply prime_of_checked 135791631319 3 [2,3,7,7,461876297] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 135791631319)^((135791631319-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 135791631319)^((135791631319-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 135791631319)^((135791631319-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h461876297 : (3 : ZMod 135791631319)^((135791631319-1)/461876297)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_461876297,h461876297,True.intro⟩

theorem prime_2987415889019 : Nat.Prime 2987415889019 := by
  apply prime_of_checked 2987415889019 2 [2,11,135791631319] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2987415889019)^((2987415889019-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2987415889019)^((2987415889019-1)/11)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h135791631319 : (2 : ZMod 2987415889019)^((2987415889019-1)/135791631319)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_135791631319,h135791631319,True.intro⟩

theorem prime_11393731 : Nat.Prime 11393731 := by
  apply prime_of_checked 11393731 2 [2,3,3,3,5,19,2221] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11393731)^((11393731-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 11393731)^((11393731-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 11393731)^((11393731-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 11393731)^((11393731-1)/19)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2221 : (2 : ZMod 11393731)^((11393731-1)/2221)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_19,h19,prime_2221,h2221,True.intro⟩

theorem prime_2987413480739 : Nat.Prime 2987413480739 := by
  apply prime_of_checked 2987413480739 2 [2,31,4229,11393731] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2987413480739)^((2987413480739-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2987413480739)^((2987413480739-1)/31)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4229 : (2 : ZMod 2987413480739)^((2987413480739-1)/4229)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11393731 : (2 : ZMod 2987413480739)^((2987413480739-1)/11393731)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_31,h31,prime_4229,h4229,prime_11393731,h11393731,True.intro⟩

theorem prime_3691 : Nat.Prime 3691 := by
  decide +kernel

theorem prime_22147 : Nat.Prime 22147 := by
  apply prime_of_checked 22147 5 [2,3,3691] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 22147)^((22147-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 22147)^((22147-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3691 : (5 : ZMod 22147)^((22147-1)/3691)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3691,h3691,True.intro⟩

theorem prime_354353 : Nat.Prime 354353 := by
  apply prime_of_checked 354353 3 [2,2,2,2,22147] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 354353)^((354353-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h22147 : (3 : ZMod 354353)^((354353-1)/22147)≠1 := power_ne_one [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_22147,h22147,True.intro⟩

theorem prime_16231493519 : Nat.Prime 16231493519 := by
  apply prime_of_checked 16231493519 13 [2,37,619,354353] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 16231493519)^((16231493519-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (13 : ZMod 16231493519)^((16231493519-1)/37)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h619 : (13 : ZMod 16231493519)^((16231493519-1)/619)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h354353 : (13 : ZMod 16231493519)^((16231493519-1)/354353)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_619,h619,prime_354353,h354353,True.intro⟩

theorem prime_1493297403749 : Nat.Prime 1493297403749 := by
  apply prime_of_checked 1493297403749 2 [2,2,23,16231493519] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1493297403749)^((1493297403749-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 1493297403749)^((1493297403749-1)/23)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16231493519 : (2 : ZMod 1493297403749)^((1493297403749-1)/16231493519)≠1 := power_ne_one [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_23,h23,prime_16231493519,h16231493519,True.intro⟩

theorem prime_2986594807499 : Nat.Prime 2986594807499 := by
  apply prime_of_checked 2986594807499 2 [2,1493297403749] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2986594807499)^((2986594807499-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1493297403749 : (2 : ZMod 2986594807499)^((2986594807499-1)/1493297403749)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1493297403749,h1493297403749,True.intro⟩

theorem prime_79537 : Nat.Prime 79537 := by
  apply prime_of_checked 79537 7 [2,2,2,2,3,1657] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 79537)^((79537-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 79537)^((79537-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1657 : (7 : ZMod 79537)^((79537-1)/1657)≠1 := power_ne_one [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1657,h1657,True.intro⟩

theorem prime_3169072229 : Nat.Prime 3169072229 := by
  apply prime_of_checked 3169072229 13 [2,2,7,1423,79537] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 3169072229)^((3169072229-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 3169072229)^((3169072229-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1423 : (13 : ZMod 3169072229)^((3169072229-1)/1423)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79537 : (13 : ZMod 3169072229)^((3169072229-1)/79537)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_1423,h1423,prime_79537,h79537,True.intro⟩

theorem prime_2985266039719 : Nat.Prime 2985266039719 := by
  apply prime_of_checked 2985266039719 13 [2,3,157,3169072229] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2985266039719)^((2985266039719-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2985266039719)^((2985266039719-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (13 : ZMod 2985266039719)^((2985266039719-1)/157)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3169072229 : (13 : ZMod 2985266039719)^((2985266039719-1)/3169072229)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_157,h157,prime_3169072229,h3169072229,True.intro⟩

theorem prime_9007 : Nat.Prime 9007 := by
  decide +kernel

theorem prime_477577 : Nat.Prime 477577 := by
  apply prime_of_checked 477577 10 [2,2,2,3,3,3,3,11,67] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 477577)^((477577-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 477577)^((477577-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 477577)^((477577-1)/11)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (10 : ZMod 477577)^((477577-1)/67)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_11,h11,prime_67,h67,True.intro⟩

theorem prime_2985266011067 : Nat.Prime 2985266011067 := by
  apply prime_of_checked 2985266011067 2 [2,347,9007,477577] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2985266011067)^((2985266011067-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (2 : ZMod 2985266011067)^((2985266011067-1)/347)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9007 : (2 : ZMod 2985266011067)^((2985266011067-1)/9007)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h477577 : (2 : ZMod 2985266011067)^((2985266011067-1)/477577)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_347,h347,prime_9007,h9007,prime_477577,h477577,True.intro⟩

theorem prime_13291 : Nat.Prime 13291 := by
  apply prime_of_checked 13291 2 [2,3,5,443] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 13291)^((13291-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 13291)^((13291-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 13291)^((13291-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h443 : (2 : ZMod 13291)^((13291-1)/443)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_443,h443,True.intro⟩

theorem prime_2985265964699 : Nat.Prime 2985265964699 := by
  apply prime_of_checked 2985265964699 2 [2,10133,11083,13291] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2985265964699)^((2985265964699-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10133 : (2 : ZMod 2985265964699)^((2985265964699-1)/10133)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11083 : (2 : ZMod 2985265964699)^((2985265964699-1)/11083)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13291 : (2 : ZMod 2985265964699)^((2985265964699-1)/13291)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_10133,h10133,prime_11083,h11083,prime_13291,h13291,True.intro⟩

theorem prime_42332077 : Nat.Prime 42332077 := by
  apply prime_of_checked 42332077 2 [2,2,3,3,19,199,311] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 42332077)^((42332077-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 42332077)^((42332077-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 42332077)^((42332077-1)/19)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 42332077)^((42332077-1)/199)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 42332077)^((42332077-1)/311)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_19,h19,prime_199,h199,prime_311,h311,True.intro⟩

theorem prime_2982294824651 : Nat.Prime 2982294824651 := by
  apply prime_of_checked 2982294824651 2 [2,5,5,1409,42332077] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2982294824651)^((2982294824651-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2982294824651)^((2982294824651-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1409 : (2 : ZMod 2982294824651)^((2982294824651-1)/1409)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h42332077 : (2 : ZMod 2982294824651)^((2982294824651-1)/42332077)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_1409,h1409,prime_42332077,h42332077,True.intro⟩

theorem prime_5437 : Nat.Prime 5437 := by
  decide +kernel

theorem prime_1624151 : Nat.Prime 1624151 := by
  apply prime_of_checked 1624151 7 [2,5,5,11,2953] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 1624151)^((1624151-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1624151)^((1624151-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 1624151)^((1624151-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2953 : (7 : ZMod 1624151)^((1624151-1)/2953)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_11,h11,prime_2953,h2953,True.intro⟩

theorem prime_2967051019633 : Nat.Prime 2967051019633 := by
  apply prime_of_checked 2967051019633 10 [2,2,2,2,3,7,5437,1624151] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2967051019633)^((2967051019633-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2967051019633)^((2967051019633-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 2967051019633)^((2967051019633-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5437 : (10 : ZMod 2967051019633)^((2967051019633-1)/5437)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1624151 : (10 : ZMod 2967051019633)^((2967051019633-1)/1624151)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_5437,h5437,prime_1624151,h1624151,True.intro⟩

theorem prime_6563 : Nat.Prime 6563 := by
  decide +kernel

theorem prime_2099 : Nat.Prime 2099 := by
  decide +kernel

theorem prime_3870557 : Nat.Prime 3870557 := by
  apply prime_of_checked 3870557 2 [2,2,461,2099] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3870557)^((3870557-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h461 : (2 : ZMod 3870557)^((3870557-1)/461)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2099 : (2 : ZMod 3870557)^((3870557-1)/2099)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_461,h461,prime_2099,h2099,True.intro⟩

theorem prime_1473343004279 : Nat.Prime 1473343004279 := by
  apply prime_of_checked 1473343004279 11 [2,29,6563,3870557] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1473343004279)^((1473343004279-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 1473343004279)^((1473343004279-1)/29)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6563 : (11 : ZMod 1473343004279)^((1473343004279-1)/6563)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3870557 : (11 : ZMod 1473343004279)^((1473343004279-1)/3870557)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_6563,h6563,prime_3870557,h3870557,True.intro⟩

theorem prime_2946686008559 : Nat.Prime 2946686008559 := by
  apply prime_of_checked 2946686008559 13 [2,1473343004279] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2946686008559)^((2946686008559-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1473343004279 : (13 : ZMod 2946686008559)^((2946686008559-1)/1473343004279)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1473343004279,h1473343004279,True.intro⟩

theorem prime_11777 : Nat.Prime 11777 := by
  apply prime_of_checked 11777 3 [2,2,2,2,2,2,2,2,2,23] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 11777)^((11777-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 11777)^((11777-1)/23)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_23,h23,True.intro⟩

end A154258.FourthWindowPrimes
