import KernelPratt
import FourthPratt001
import FourthPratt035
import FourthPratt017
import FourthPratt002
import FourthPratt009
import FourthPratt013
import FourthPratt006
import FourthPratt010
import FourthPratt005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_642487 : Nat.Prime 642487 := by
  apply prime_of_checked 642487 3 [2,3,13,8237] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 642487)^((642487-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 642487)^((642487-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 642487)^((642487-1)/13)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8237 : (3 : ZMod 642487)^((642487-1)/8237)≠1 := power_ne_one [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_8237,h8237,True.intro⟩

theorem prime_2999568777109 : Nat.Prime 2999568777109 := by
  apply prime_of_checked 2999568777109 6 [2,2,3,389057,642487] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2999568777109)^((2999568777109-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2999568777109)^((2999568777109-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h389057 : (6 : ZMod 2999568777109)^((2999568777109-1)/389057)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h642487 : (6 : ZMod 2999568777109)^((2999568777109-1)/642487)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_389057,h389057,prime_642487,h642487,True.intro⟩

theorem prime_883 : Nat.Prime 883 := by
  decide +kernel

theorem prime_21193 : Nat.Prime 21193 := by
  apply prime_of_checked 21193 11 [2,2,2,3,883] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 21193)^((21193-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 21193)^((21193-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h883 : (11 : ZMod 21193)^((21193-1)/883)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_883,h883,True.intro⟩

theorem prime_82652701 : Nat.Prime 82652701 := by
  apply prime_of_checked 82652701 2 [2,2,3,5,5,13,21193] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 82652701)^((82652701-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 82652701)^((82652701-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 82652701)^((82652701-1)/5)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 82652701)^((82652701-1)/13)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h21193 : (2 : ZMod 82652701)^((82652701-1)/21193)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_13,h13,prime_21193,h21193,True.intro⟩

theorem prime_10414240327 : Nat.Prime 10414240327 := by
  apply prime_of_checked 10414240327 3 [2,3,3,7,82652701] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 10414240327)^((10414240327-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 10414240327)^((10414240327-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 10414240327)^((10414240327-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h82652701 : (3 : ZMod 10414240327)^((10414240327-1)/82652701)≠1 := power_ne_one [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_82652701,h82652701,True.intro⟩

theorem prime_2999301214177 : Nat.Prime 2999301214177 := by
  apply prime_of_checked 2999301214177 13 [2,2,2,2,2,3,3,10414240327] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2999301214177)^((2999301214177-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2999301214177)^((2999301214177-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10414240327 : (13 : ZMod 2999301214177)^((2999301214177-1)/10414240327)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_10414240327,h10414240327,True.intro⟩

theorem prime_53299 : Nat.Prime 53299 := by
  apply prime_of_checked 53299 2 [2,3,3,3,3,7,47] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 53299)^((53299-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 53299)^((53299-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 53299)^((53299-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 53299)^((53299-1)/47)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_47,h47,True.intro⟩

theorem prime_1279177 : Nat.Prime 1279177 := by
  apply prime_of_checked 1279177 10 [2,2,2,3,53299] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 1279177)^((1279177-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1279177)^((1279177-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53299 : (10 : ZMod 1279177)^((1279177-1)/53299)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_53299,h53299,True.intro⟩

theorem prime_2999181419387 : Nat.Prime 2999181419387 := by
  apply prime_of_checked 2999181419387 2 [2,43,137,199,1279177] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999181419387)^((2999181419387-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 2999181419387)^((2999181419387-1)/43)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (2 : ZMod 2999181419387)^((2999181419387-1)/137)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 2999181419387)^((2999181419387-1)/199)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1279177 : (2 : ZMod 2999181419387)^((2999181419387-1)/1279177)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_137,h137,prime_199,h199,prime_1279177,h1279177,True.intro⟩

theorem prime_3167 : Nat.Prime 3167 := by
  decide +kernel

theorem prime_12460661 : Nat.Prime 12460661 := by
  apply prime_of_checked 12460661 2 [2,2,5,17,67,547] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12460661)^((12460661-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 12460661)^((12460661-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 12460661)^((12460661-1)/17)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 12460661)^((12460661-1)/67)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h547 : (2 : ZMod 12460661)^((12460661-1)/547)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_17,h17,prime_67,h67,prime_547,h547,True.intro⟩

theorem prime_2999181417413 : Nat.Prime 2999181417413 := by
  apply prime_of_checked 2999181417413 2 [2,2,19,3167,12460661] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999181417413)^((2999181417413-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2999181417413)^((2999181417413-1)/19)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3167 : (2 : ZMod 2999181417413)^((2999181417413-1)/3167)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h12460661 : (2 : ZMod 2999181417413)^((2999181417413-1)/12460661)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_3167,h3167,prime_12460661,h12460661,True.intro⟩

theorem prime_1447 : Nat.Prime 1447 := by
  decide +kernel

theorem prime_13775441 : Nat.Prime 13775441 := by
  apply prime_of_checked 13775441 3 [2,2,2,2,5,7,17,1447] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 13775441)^((13775441-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 13775441)^((13775441-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 13775441)^((13775441-1)/7)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 13775441)^((13775441-1)/17)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1447 : (3 : ZMod 13775441)^((13775441-1)/1447)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_17,h17,prime_1447,h1447,True.intro⟩

theorem prime_2998913505701 : Nat.Prime 2998913505701 := by
  apply prime_of_checked 2998913505701 10 [2,2,5,5,7,311,13775441] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2998913505701)^((2998913505701-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 2998913505701)^((2998913505701-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 2998913505701)^((2998913505701-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,false,true,false,true,false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h311 : (10 : ZMod 2998913505701)^((2998913505701-1)/311)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13775441 : (10 : ZMod 2998913505701)^((2998913505701-1)/13775441)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_7,h7,prime_311,h311,prime_13775441,h13775441,True.intro⟩

theorem prime_6271 : Nat.Prime 6271 := by
  decide +kernel

theorem prime_18392771 : Nat.Prime 18392771 := by
  apply prime_of_checked 18392771 2 [2,5,11,271,617] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18392771)^((18392771-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,true,true,false,false,true,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 18392771)^((18392771-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 18392771)^((18392771-1)/11)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h271 : (2 : ZMod 18392771)^((18392771-1)/271)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h617 : (2 : ZMod 18392771)^((18392771-1)/617)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_11,h11,prime_271,h271,prime_617,h617,True.intro⟩

theorem prime_2998867740467 : Nat.Prime 2998867740467 := by
  apply prime_of_checked 2998867740467 2 [2,13,6271,18392771] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998867740467)^((2998867740467-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2998867740467)^((2998867740467-1)/13)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6271 : (2 : ZMod 2998867740467)^((2998867740467-1)/6271)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h18392771 : (2 : ZMod 2998867740467)^((2998867740467-1)/18392771)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_6271,h6271,prime_18392771,h18392771,True.intro⟩

theorem prime_6547 : Nat.Prime 6547 := by
  decide +kernel

theorem prime_3137 : Nat.Prime 3137 := by
  decide +kernel

theorem prime_76342033 : Nat.Prime 76342033 := by
  apply prime_of_checked 76342033 10 [2,2,2,2,3,3,13,13,3137] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 76342033)^((76342033-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 76342033)^((76342033-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 76342033)^((76342033-1)/13)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3137 : (10 : ZMod 76342033)^((76342033-1)/3137)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_13,h13,prime_3137,h3137,True.intro⟩

theorem prime_2998867740307 : Nat.Prime 2998867740307 := by
  apply prime_of_checked 2998867740307 2 [2,3,6547,76342033] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998867740307)^((2998867740307-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2998867740307)^((2998867740307-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6547 : (2 : ZMod 2998867740307)^((2998867740307-1)/6547)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h76342033 : (2 : ZMod 2998867740307)^((2998867740307-1)/76342033)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_6547,h6547,prime_76342033,h76342033,True.intro⟩

theorem prime_463 : Nat.Prime 463 := by
  decide +kernel

theorem prime_2998867737451 : Nat.Prime 2998867737451 := by
  apply prime_of_checked 2998867737451 3 [2,3,5,5,13,31,109,463,983] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2998867737451)^((2998867737451-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2998867737451)^((2998867737451-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2998867737451)^((2998867737451-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2998867737451)^((2998867737451-1)/13)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 2998867737451)^((2998867737451-1)/31)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 2998867737451)^((2998867737451-1)/109)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h463 : (3 : ZMod 2998867737451)^((2998867737451-1)/463)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h983 : (3 : ZMod 2998867737451)^((2998867737451-1)/983)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_13,h13,prime_31,h31,prime_109,h109,prime_463,h463,prime_983,h983,True.intro⟩

theorem prime_14214439 : Nat.Prime 14214439 := by
  apply prime_of_checked 14214439 6 [2,3,3,7,37,3049] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 14214439)^((14214439-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 14214439)^((14214439-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 14214439)^((14214439-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 14214439)^((14214439-1)/37)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3049 : (6 : ZMod 14214439)^((14214439-1)/3049)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_37,h37,prime_3049,h3049,True.intro⟩

theorem prime_71384912659 : Nat.Prime 71384912659 := by
  apply prime_of_checked 71384912659 3 [2,3,3,3,3,31,14214439] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 71384912659)^((71384912659-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 71384912659)^((71384912659-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 71384912659)^((71384912659-1)/31)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h14214439 : (3 : ZMod 71384912659)^((71384912659-1)/14214439)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_31,h31,prime_14214439,h14214439,True.intro⟩

theorem prime_2998166331679 : Nat.Prime 2998166331679 := by
  apply prime_of_checked 2998166331679 6 [2,3,7,71384912659] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2998166331679)^((2998166331679-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2998166331679)^((2998166331679-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 2998166331679)^((2998166331679-1)/7)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,true,false,false,true,false,false,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71384912659 : (6 : ZMod 2998166331679)^((2998166331679-1)/71384912659)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_71384912659,h71384912659,True.intro⟩

theorem prime_14519 : Nat.Prime 14519 := by
  apply prime_of_checked 14519 13 [2,7,17,61] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 14519)^((14519-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 14519)^((14519-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 14519)^((14519-1)/17)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (13 : ZMod 14519)^((14519-1)/61)≠1 := power_ne_one [false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_17,h17,prime_61,h61,True.intro⟩

theorem prime_34415209 : Nat.Prime 34415209 := by
  apply prime_of_checked 34415209 7 [2,2,2,3,3,17,31,907] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 34415209)^((34415209-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 34415209)^((34415209-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 34415209)^((34415209-1)/17)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 34415209)^((34415209-1)/31)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h907 : (7 : ZMod 34415209)^((34415209-1)/907)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_17,h17,prime_31,h31,prime_907,h907,True.intro⟩

theorem prime_2998046516827 : Nat.Prime 2998046516827 := by
  apply prime_of_checked 2998046516827 2 [2,3,14519,34415209] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998046516827)^((2998046516827-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2998046516827)^((2998046516827-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14519 : (2 : ZMod 2998046516827)^((2998046516827-1)/14519)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h34415209 : (2 : ZMod 2998046516827)^((2998046516827-1)/34415209)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_14519,h14519,prime_34415209,h34415209,True.intro⟩

theorem prime_30839 : Nat.Prime 30839 := by
  apply prime_of_checked 30839 7 [2,17,907] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 30839)^((30839-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 30839)^((30839-1)/17)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h907 : (7 : ZMod 30839)^((30839-1)/907)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_907,h907,True.intro⟩

theorem prime_3637 : Nat.Prime 3637 := by
  decide +kernel

end A154258.FourthWindowPrimes
