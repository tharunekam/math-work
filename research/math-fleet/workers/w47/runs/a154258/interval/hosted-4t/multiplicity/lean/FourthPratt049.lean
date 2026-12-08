import KernelPratt
import FourthPratt001
import FourthPratt003
import FourthPratt017
import FourthPratt048
import FourthPratt014
import FourthPratt004
import FourthPratt005
import FourthPratt002
import FourthPratt006
import FourthPratt009
import FourthPratt023
import FourthPratt016
import FourthPratt011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_1499844310319 : Nat.Prime 1499844310319 := by
  apply prime_of_checked 1499844310319 11 [2,89,199,42342169] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1499844310319)^((1499844310319-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (11 : ZMod 1499844310319)^((1499844310319-1)/89)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (11 : ZMod 1499844310319)^((1499844310319-1)/199)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h42342169 : (11 : ZMod 1499844310319)^((1499844310319-1)/42342169)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_89,h89,prime_199,h199,prime_42342169,h42342169,True.intro⟩

theorem prime_2999688620639 : Nat.Prime 2999688620639 := by
  apply prime_of_checked 2999688620639 7 [2,1499844310319] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999688620639)^((2999688620639-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499844310319 : (7 : ZMod 2999688620639)^((2999688620639-1)/1499844310319)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499844310319,h1499844310319,True.intro⟩

theorem prime_31573 : Nat.Prime 31573 := by
  apply prime_of_checked 31573 5 [2,2,3,3,877] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 31573)^((31573-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 31573)^((31573-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h877 : (5 : ZMod 31573)^((31573-1)/877)≠1 := power_ne_one [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_877,h877,True.intro⟩

theorem prime_172514873 : Nat.Prime 172514873 := by
  apply prime_of_checked 172514873 3 [2,2,2,683,31573] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 172514873)^((172514873-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h683 : (3 : ZMod 172514873)^((172514873-1)/683)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31573 : (3 : ZMod 172514873)^((172514873-1)/31573)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_683,h683,prime_31573,h31573,True.intro⟩

theorem prime_345029747 : Nat.Prime 345029747 := by
  apply prime_of_checked 345029747 2 [2,172514873] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 345029747)^((345029747-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h172514873 : (2 : ZMod 345029747)^((345029747-1)/172514873)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_172514873,h172514873,True.intro⟩

theorem prime_2999688620419 : Nat.Prime 2999688620419 := by
  apply prime_of_checked 2999688620419 2 [2,3,3,3,7,23,345029747] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999688620419)^((2999688620419-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999688620419)^((2999688620419-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999688620419)^((2999688620419-1)/7)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2999688620419)^((2999688620419-1)/23)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h345029747 : (2 : ZMod 2999688620419)^((2999688620419-1)/345029747)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_23,h23,prime_345029747,h345029747,True.intro⟩

theorem prime_2729 : Nat.Prime 2729 := by
  decide +kernel

theorem prime_12413 : Nat.Prime 12413 := by
  apply prime_of_checked 12413 2 [2,2,29,107] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12413)^((12413-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 12413)^((12413-1)/29)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 12413)^((12413-1)/107)≠1 := power_ne_one [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_29,h29,prime_107,h107,True.intro⟩

theorem prime_173783 : Nat.Prime 173783 := by
  apply prime_of_checked 173783 7 [2,7,12413] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 173783)^((173783-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 173783)^((173783-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12413 : (7 : ZMod 173783)^((173783-1)/12413)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_12413,h12413,True.intro⟩

theorem prime_2845522843 : Nat.Prime 2845522843 := by
  apply prime_of_checked 2845522843 3 [2,3,2729,173783] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2845522843)^((2845522843-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2845522843)^((2845522843-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2729 : (3 : ZMod 2845522843)^((2845522843-1)/2729)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h173783 : (3 : ZMod 2845522843)^((2845522843-1)/173783)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_2729,h2729,prime_173783,h173783,True.intro⟩

theorem prime_2999181076523 : Nat.Prime 2999181076523 := by
  apply prime_of_checked 2999181076523 5 [2,17,31,2845522843] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999181076523)^((2999181076523-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 2999181076523)^((2999181076523-1)/17)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 2999181076523)^((2999181076523-1)/31)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2845522843 : (5 : ZMod 2999181076523)^((2999181076523-1)/2845522843)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_31,h31,prime_2845522843,h2845522843,True.intro⟩

theorem prime_47791 : Nat.Prime 47791 := by
  apply prime_of_checked 47791 7 [2,3,3,3,3,5,59] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 47791)^((47791-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 47791)^((47791-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 47791)^((47791-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 47791)^((47791-1)/59)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_59,h59,True.intro⟩

theorem prime_2999181076291 : Nat.Prime 2999181076291 := by
  apply prime_of_checked 2999181076291 15 [2,3,3,5,7,23,61,71,47791] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (15 : ZMod 2999181076291)^((2999181076291-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 2999181076291)^((2999181076291-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,true,true,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 2999181076291)^((2999181076291-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (15 : ZMod 2999181076291)^((2999181076291-1)/7)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (15 : ZMod 2999181076291)^((2999181076291-1)/23)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,false,false,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (15 : ZMod 2999181076291)^((2999181076291-1)/61)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (15 : ZMod 2999181076291)^((2999181076291-1)/71)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47791 : (15 : ZMod 2999181076291)^((2999181076291-1)/47791)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_23,h23,prime_61,h61,prime_71,h71,prime_47791,h47791,True.intro⟩

theorem prime_111091 : Nat.Prime 111091 := by
  apply prime_of_checked 111091 2 [2,3,5,7,23,23] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 111091)^((111091-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 111091)^((111091-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 111091)^((111091-1)/5)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 111091)^((111091-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 111091)^((111091-1)/23)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_23,h23,prime_23,h23,True.intro⟩

theorem prime_133975747 : Nat.Prime 133975747 := by
  apply prime_of_checked 133975747 3 [2,3,3,67,111091] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 133975747)^((133975747-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 133975747)^((133975747-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (3 : ZMod 133975747)^((133975747-1)/67)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h111091 : (3 : ZMod 133975747)^((133975747-1)/111091)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_67,h67,prime_111091,h111091,True.intro⟩

theorem prime_2999181072343 : Nat.Prime 2999181072343 := by
  apply prime_of_checked 2999181072343 3 [2,3,7,13,41,133975747] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999181072343)^((2999181072343-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999181072343)^((2999181072343-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2999181072343)^((2999181072343-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2999181072343)^((2999181072343-1)/13)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 2999181072343)^((2999181072343-1)/41)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h133975747 : (3 : ZMod 2999181072343)^((2999181072343-1)/133975747)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_41,h41,prime_133975747,h133975747,True.intro⟩

theorem prime_212593 : Nat.Prime 212593 := by
  apply prime_of_checked 212593 5 [2,2,2,2,3,43,103] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 212593)^((212593-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 212593)^((212593-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 212593)^((212593-1)/43)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 212593)^((212593-1)/103)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_43,h43,prime_103,h103,True.intro⟩

theorem prime_1275559 : Nat.Prime 1275559 := by
  apply prime_of_checked 1275559 3 [2,3,212593] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1275559)^((1275559-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1275559)^((1275559-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h212593 : (3 : ZMod 1275559)^((1275559-1)/212593)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_212593,h212593,True.intro⟩

theorem prime_2999181058813 : Nat.Prime 2999181058813 := by
  apply prime_of_checked 2999181058813 2 [2,2,3,3,3,3,3,41,59,1275559] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999181058813)^((2999181058813-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999181058813)^((2999181058813-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 2999181058813)^((2999181058813-1)/41)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2999181058813)^((2999181058813-1)/59)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1275559 : (2 : ZMod 2999181058813)^((2999181058813-1)/1275559)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_41,h41,prime_59,h59,prime_1275559,h1275559,True.intro⟩

theorem prime_9349651 : Nat.Prime 9349651 := by
  apply prime_of_checked 9349651 3 [2,3,3,5,5,79,263] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 9349651)^((9349651-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 9349651)^((9349651-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 9349651)^((9349651-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 9349651)^((9349651-1)/79)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (3 : ZMod 9349651)^((9349651-1)/263)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_79,h79,prime_263,h263,True.intro⟩

theorem prime_34874198231 : Nat.Prime 34874198231 := by
  apply prime_of_checked 34874198231 11 [2,5,373,9349651] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 34874198231)^((34874198231-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 34874198231)^((34874198231-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h373 : (11 : ZMod 34874198231)^((34874198231-1)/373)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h9349651 : (11 : ZMod 34874198231)^((34874198231-1)/9349651)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_373,h373,prime_9349651,h9349651,True.intro⟩

theorem prime_2999181047867 : Nat.Prime 2999181047867 := by
  apply prime_of_checked 2999181047867 2 [2,43,34874198231] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999181047867)^((2999181047867-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 2999181047867)^((2999181047867-1)/43)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h34874198231 : (2 : ZMod 2999181047867)^((2999181047867-1)/34874198231)≠1 := power_ne_one [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_34874198231,h34874198231,True.intro⟩

theorem prime_56087 : Nat.Prime 56087 := by
  apply prime_of_checked 56087 5 [2,29,967] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 56087)^((56087-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 56087)^((56087-1)/29)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h967 : (5 : ZMod 56087)^((56087-1)/967)≠1 := power_ne_one [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_967,h967,True.intro⟩

theorem prime_39551 : Nat.Prime 39551 := by
  apply prime_of_checked 39551 7 [2,5,5,7,113] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 39551)^((39551-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 39551)^((39551-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 39551)^((39551-1)/7)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (7 : ZMod 39551)^((39551-1)/113)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_7,h7,prime_113,h113,True.intro⟩

theorem prime_79103 : Nat.Prime 79103 := by
  apply prime_of_checked 79103 5 [2,39551] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 79103)^((79103-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39551 : (5 : ZMod 79103)^((79103-1)/39551)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_39551,h39551,True.intro⟩

theorem prime_2999175373637 : Nat.Prime 2999175373637 := by
  apply prime_of_checked 2999175373637 2 [2,2,13,13,56087,79103] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999175373637)^((2999175373637-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2999175373637)^((2999175373637-1)/13)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h56087 : (2 : ZMod 2999175373637)^((2999175373637-1)/56087)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79103 : (2 : ZMod 2999175373637)^((2999175373637-1)/79103)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_13,h13,prime_56087,h56087,prime_79103,h79103,True.intro⟩

theorem prime_27923551 : Nat.Prime 27923551 := by
  apply prime_of_checked 27923551 12 [2,3,5,5,186157] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (12 : ZMod 27923551)^((27923551-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 27923551)^((27923551-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 27923551)^((27923551-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h186157 : (12 : ZMod 27923551)^((27923551-1)/186157)≠1 := power_ne_one [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_186157,h186157,True.intro⟩

theorem prime_2999156918707 : Nat.Prime 2999156918707 := by
  apply prime_of_checked 2999156918707 11 [2,3,3,3,3,3,13,17,27923551] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2999156918707)^((2999156918707-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2999156918707)^((2999156918707-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 2999156918707)^((2999156918707-1)/13)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (11 : ZMod 2999156918707)^((2999156918707-1)/17)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h27923551 : (11 : ZMod 2999156918707)^((2999156918707-1)/27923551)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_13,h13,prime_17,h17,prime_27923551,h27923551,True.intro⟩

theorem prime_126337 : Nat.Prime 126337 := by
  apply prime_of_checked 126337 5 [2,2,2,2,2,2,2,3,7,47] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 126337)^((126337-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 126337)^((126337-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 126337)^((126337-1)/7)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 126337)^((126337-1)/47)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_47,h47,True.intro⟩

end A154258.FourthWindowPrimes
