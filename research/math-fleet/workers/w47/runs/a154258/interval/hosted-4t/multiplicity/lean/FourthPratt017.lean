import KernelPratt
import FourthPratt001
import FourthPratt004
import FourthPratt016
import FourthPratt006
import FourthPratt007
import FourthPratt002
import FourthPratt010
import FourthPratt003
import FourthPratt005
import FourthPratt013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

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

theorem prime_1151 : Nat.Prime 1151 := by
  decide +kernel

theorem prime_8363 : Nat.Prime 8363 := by
  decide +kernel

theorem prime_11987 : Nat.Prime 11987 := by
  apply prime_of_checked 11987 2 [2,13,461] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11987)^((11987-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 11987)^((11987-1)/13)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h461 : (2 : ZMod 11987)^((11987-1)/461)≠1 := power_ne_one [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_461,h461,True.intro⟩

theorem prime_3000000131207 : Nat.Prime 3000000131207 := by
  apply prime_of_checked 3000000131207 5 [2,13,1151,8363,11987] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3000000131207)^((3000000131207-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 3000000131207)^((3000000131207-1)/13)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1151 : (5 : ZMod 3000000131207)^((3000000131207-1)/1151)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8363 : (5 : ZMod 3000000131207)^((3000000131207-1)/8363)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11987 : (5 : ZMod 3000000131207)^((3000000131207-1)/11987)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_1151,h1151,prime_8363,h8363,prime_11987,h11987,True.intro⟩

theorem prime_32833 : Nat.Prime 32833 := by
  apply prime_of_checked 32833 5 [2,2,2,2,2,2,3,3,3,19] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 32833)^((32833-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 32833)^((32833-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 32833)^((32833-1)/19)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_19,h19,True.intro⟩

theorem prime_1305307 : Nat.Prime 1305307 := by
  apply prime_of_checked 1305307 2 [2,3,3,127,571] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1305307)^((1305307-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1305307)^((1305307-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 1305307)^((1305307-1)/127)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h571 : (2 : ZMod 1305307)^((1305307-1)/571)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_127,h127,prime_571,h571,True.intro⟩

theorem prime_3000000131171 : Nat.Prime 3000000131171 := by
  apply prime_of_checked 3000000131171 2 [2,5,7,32833,1305307] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000131171)^((3000000131171-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3000000131171)^((3000000131171-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3000000131171)^((3000000131171-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h32833 : (2 : ZMod 3000000131171)^((3000000131171-1)/32833)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1305307 : (2 : ZMod 3000000131171)^((3000000131171-1)/1305307)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_32833,h32833,prime_1305307,h1305307,True.intro⟩

theorem prime_199 : Nat.Prime 199 := by
  decide +kernel

theorem prime_2861 : Nat.Prime 2861 := by
  decide +kernel

theorem prime_1138679 : Nat.Prime 1138679 := by
  apply prime_of_checked 1138679 11 [2,199,2861] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1138679)^((1138679-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (11 : ZMod 1138679)^((1138679-1)/199)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2861 : (11 : ZMod 1138679)^((1138679-1)/2861)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_199,h199,prime_2861,h2861,True.intro⟩

theorem prime_3000000131129 : Nat.Prime 3000000131129 := by
  apply prime_of_checked 3000000131129 12 [2,2,2,7,7,11,13,47,1138679] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (12 : ZMod 3000000131129)^((3000000131129-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (12 : ZMod 3000000131129)^((3000000131129-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (12 : ZMod 3000000131129)^((3000000131129-1)/11)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (12 : ZMod 3000000131129)^((3000000131129-1)/13)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (12 : ZMod 3000000131129)^((3000000131129-1)/47)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1138679 : (12 : ZMod 3000000131129)^((3000000131129-1)/1138679)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_7,h7,prime_11,h11,prime_13,h13,prime_47,h47,prime_1138679,h1138679,True.intro⟩

theorem prime_18133 : Nat.Prime 18133 := by
  apply prime_of_checked 18133 5 [2,2,3,1511] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 18133)^((18133-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 18133)^((18133-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (5 : ZMod 18133)^((18133-1)/1511)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1511,h1511,True.intro⟩

theorem prime_72533 : Nat.Prime 72533 := by
  apply prime_of_checked 72533 2 [2,2,18133] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 72533)^((72533-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18133 : (2 : ZMod 72533)^((72533-1)/18133)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_18133,h18133,True.intro⟩

theorem prime_3000000131039 : Nat.Prime 3000000131039 := by
  apply prime_of_checked 3000000131039 7 [2,23,73,109,113,72533] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 3000000131039)^((3000000131039-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 3000000131039)^((3000000131039-1)/23)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (7 : ZMod 3000000131039)^((3000000131039-1)/73)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (7 : ZMod 3000000131039)^((3000000131039-1)/109)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (7 : ZMod 3000000131039)^((3000000131039-1)/113)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h72533 : (7 : ZMod 3000000131039)^((3000000131039-1)/72533)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_73,h73,prime_109,h109,prime_113,h113,prime_72533,h72533,True.intro⟩

theorem prime_3049 : Nat.Prime 3049 := by
  decide +kernel

theorem prime_20000000873 : Nat.Prime 20000000873 := by
  apply prime_of_checked 20000000873 3 [2,2,2,79,97,107,3049] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 20000000873)^((20000000873-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 20000000873)^((20000000873-1)/79)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 20000000873)^((20000000873-1)/97)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 20000000873)^((20000000873-1)/107)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3049 : (3 : ZMod 20000000873)^((20000000873-1)/3049)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_79,h79,prime_97,h97,prime_107,h107,prime_3049,h3049,True.intro⟩

theorem prime_3000000130951 : Nat.Prime 3000000130951 := by
  apply prime_of_checked 3000000130951 3 [2,3,5,5,20000000873] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000130951)^((3000000130951-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3000000130951)^((3000000130951-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3000000130951)^((3000000130951-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20000000873 : (3 : ZMod 3000000130951)^((3000000130951-1)/20000000873)≠1 := power_ne_one [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_20000000873,h20000000873,True.intro⟩

theorem prime_521 : Nat.Prime 521 := by
  decide +kernel

end A154258.FourthWindowPrimes
