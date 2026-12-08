import KernelPratt
import FourthPratt001
import FourthPratt028
import FourthPratt002
import FourthPratt006
import FourthPratt017
import FourthPratt005
import FourthPratt003
import FourthPratt023
import FourthPratt011
import FourthPratt013
import FourthPratt007

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_1793017 : Nat.Prime 1793017 := by
  apply prime_of_checked 1793017 5 [2,2,2,3,3,3,3,2767] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1793017)^((1793017-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1793017)^((1793017-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2767 : (5 : ZMod 1793017)^((1793017-1)/2767)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_2767,h2767,True.intro⟩

theorem prime_2043275554759 : Nat.Prime 2043275554759 := by
  apply prime_of_checked 2043275554759 6 [2,3,189929,1793017] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2043275554759)^((2043275554759-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2043275554759)^((2043275554759-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h189929 : (6 : ZMod 2043275554759)^((2043275554759-1)/189929)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1793017 : (6 : ZMod 2043275554759)^((2043275554759-1)/1793017)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_189929,h189929,prime_1793017,h1793017,True.intro⟩

theorem prime_1979 : Nat.Prime 1979 := by
  decide +kernel

theorem prime_1283 : Nat.Prime 1283 := by
  decide +kernel

theorem prime_148829 : Nat.Prime 148829 := by
  apply prime_of_checked 148829 2 [2,2,29,1283] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 148829)^((148829-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 148829)^((148829-1)/29)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1283 : (2 : ZMod 148829)^((148829-1)/1283)≠1 := power_ne_one [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_29,h29,prime_1283,h1283,True.intro⟩

theorem prime_297659 : Nat.Prime 297659 := by
  apply prime_of_checked 297659 2 [2,148829] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 297659)^((297659-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h148829 : (2 : ZMod 297659)^((297659-1)/148829)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_148829,h148829,True.intro⟩

theorem prime_28275223729 : Nat.Prime 28275223729 := by
  apply prime_of_checked 28275223729 19 [2,2,2,2,3,1979,297659] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 28275223729)^((28275223729-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 28275223729)^((28275223729-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1979 : (19 : ZMod 28275223729)^((28275223729-1)/1979)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h297659 : (19 : ZMod 28275223729)^((28275223729-1)/297659)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1979,h1979,prime_297659,h297659,True.intro⟩

theorem prime_1187559396619 : Nat.Prime 1187559396619 := by
  apply prime_of_checked 1187559396619 2 [2,3,7,28275223729] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1187559396619)^((1187559396619-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1187559396619)^((1187559396619-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1187559396619)^((1187559396619-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h28275223729 : (2 : ZMod 1187559396619)^((1187559396619-1)/28275223729)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_28275223729,h28275223729,True.intro⟩

theorem prime_219091 : Nat.Prime 219091 := by
  apply prime_of_checked 219091 2 [2,3,5,67,109] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 219091)^((219091-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 219091)^((219091-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 219091)^((219091-1)/5)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 219091)^((219091-1)/67)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 219091)^((219091-1)/109)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_67,h67,prime_109,h109,True.intro⟩

theorem prime_3505457 : Nat.Prime 3505457 := by
  apply prime_of_checked 3505457 3 [2,2,2,2,219091] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3505457)^((3505457-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h219091 : (3 : ZMod 3505457)^((3505457-1)/219091)≠1 := power_ne_one [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_219091,h219091,True.intro⟩

theorem prime_259403819 : Nat.Prime 259403819 := by
  apply prime_of_checked 259403819 2 [2,37,3505457] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 259403819)^((259403819-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 259403819)^((259403819-1)/37)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3505457 : (2 : ZMod 259403819)^((259403819-1)/3505457)≠1 := power_ne_one [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_3505457,h3505457,True.intro⟩

theorem prime_1187550683383 : Nat.Prime 1187550683383 := by
  apply prime_of_checked 1187550683383 6 [2,3,7,109,259403819] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 1187550683383)^((1187550683383-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1187550683383)^((1187550683383-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1187550683383)^((1187550683383-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (6 : ZMod 1187550683383)^((1187550683383-1)/109)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h259403819 : (6 : ZMod 1187550683383)^((1187550683383-1)/259403819)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_109,h109,prime_259403819,h259403819,True.intro⟩

theorem prime_2683 : Nat.Prime 2683 := by
  decide +kernel

theorem prime_10733 : Nat.Prime 10733 := by
  apply prime_of_checked 10733 2 [2,2,2683] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10733)^((10733-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2683 : (2 : ZMod 10733)^((10733-1)/2683)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2683,h2683,True.intro⟩

theorem prime_21467 : Nat.Prime 21467 := by
  apply prime_of_checked 21467 2 [2,10733] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 21467)^((21467-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10733 : (2 : ZMod 21467)^((21467-1)/10733)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_10733,h10733,True.intro⟩

theorem prime_4817 : Nat.Prime 4817 := by
  decide +kernel

theorem prime_9219739 : Nat.Prime 9219739 := by
  apply prime_of_checked 9219739 2 [2,3,11,29,4817] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 9219739)^((9219739-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 9219739)^((9219739-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,true,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 9219739)^((9219739-1)/11)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 9219739)^((9219739-1)/29)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4817 : (2 : ZMod 9219739)^((9219739-1)/4817)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_29,h29,prime_4817,h4817,True.intro⟩

theorem prime_1187520822679 : Nat.Prime 1187520822679 := by
  apply prime_of_checked 1187520822679 3 [2,3,21467,9219739] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1187520822679)^((1187520822679-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1187520822679)^((1187520822679-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21467 : (3 : ZMod 1187520822679)^((1187520822679-1)/21467)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9219739 : (3 : ZMod 1187520822679)^((1187520822679-1)/9219739)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_21467,h21467,prime_9219739,h9219739,True.intro⟩

theorem prime_1061 : Nat.Prime 1061 := by
  decide +kernel

theorem prime_70248961 : Nat.Prime 70248961 := by
  apply prime_of_checked 70248961 17 [2,2,2,2,2,2,2,2,2,3,3,5,3049] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 70248961)^((70248961-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 70248961)^((70248961-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 70248961)^((70248961-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3049 : (17 : ZMod 70248961)^((70248961-1)/3049)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_3049,h3049,True.intro⟩

theorem prime_596273180969 : Nat.Prime 596273180969 := by
  apply prime_of_checked 596273180969 3 [2,2,2,1061,70248961] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 596273180969)^((596273180969-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1061 : (3 : ZMod 596273180969)^((596273180969-1)/1061)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h70248961 : (3 : ZMod 596273180969)^((596273180969-1)/70248961)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_1061,h1061,prime_70248961,h70248961,True.intro⟩

theorem prime_36479 : Nat.Prime 36479 := by
  apply prime_of_checked 36479 7 [2,13,23,61] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 36479)^((36479-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 36479)^((36479-1)/13)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 36479)^((36479-1)/23)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (7 : ZMod 36479)^((36479-1)/61)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13,h13,prime_23,h23,prime_61,h61,True.intro⟩

theorem prime_510707 : Nat.Prime 510707 := by
  apply prime_of_checked 510707 2 [2,7,36479] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 510707)^((510707-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 510707)^((510707-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h36479 : (2 : ZMod 510707)^((510707-1)/36479)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_36479,h36479,True.intro⟩

theorem prime_247634674403 : Nat.Prime 247634674403 := by
  apply prime_of_checked 247634674403 2 [2,23,83,127,510707] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 247634674403)^((247634674403-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 247634674403)^((247634674403-1)/23)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 247634674403)^((247634674403-1)/83)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 247634674403)^((247634674403-1)/127)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h510707 : (2 : ZMod 247634674403)^((247634674403-1)/510707)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_83,h83,prime_127,h127,prime_510707,h510707,True.intro⟩

theorem prime_495269348807 : Nat.Prime 495269348807 := by
  apply prime_of_checked 495269348807 5 [2,247634674403] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 495269348807)^((495269348807-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h247634674403 : (5 : ZMod 495269348807)^((495269348807-1)/247634674403)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_247634674403,h247634674403,True.intro⟩

theorem prime_19895129 : Nat.Prime 19895129 := by
  apply prime_of_checked 19895129 3 [2,2,2,11,19,73,163] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 19895129)^((19895129-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 19895129)^((19895129-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 19895129)^((19895129-1)/19)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 19895129)^((19895129-1)/73)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (3 : ZMod 19895129)^((19895129-1)/163)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_19,h19,prime_73,h73,prime_163,h163,True.intro⟩

theorem prime_495269341327 : Nat.Prime 495269341327 := by
  apply prime_of_checked 495269341327 5 [2,3,3,3,461,19895129] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 495269341327)^((495269341327-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 495269341327)^((495269341327-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h461 : (5 : ZMod 495269341327)^((495269341327-1)/461)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19895129 : (5 : ZMod 495269341327)^((495269341327-1)/19895129)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_461,h461,prime_19895129,h19895129,True.intro⟩

theorem prime_1481 : Nat.Prime 1481 := by
  decide +kernel

theorem prime_16073 : Nat.Prime 16073 := by
  apply prime_of_checked 16073 3 [2,2,2,7,7,41] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 16073)^((16073-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 16073)^((16073-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 16073)^((16073-1)/41)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_7,h7,prime_41,h41,True.intro⟩

theorem prime_495268375079 : Nat.Prime 495268375079 := by
  apply prime_of_checked 495268375079 7 [2,101,103,1481,16073] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 495268375079)^((495268375079-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (7 : ZMod 495268375079)^((495268375079-1)/101)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (7 : ZMod 495268375079)^((495268375079-1)/103)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1481 : (7 : ZMod 495268375079)^((495268375079-1)/1481)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16073 : (7 : ZMod 495268375079)^((495268375079-1)/16073)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_101,h101,prime_103,h103,prime_1481,h1481,prime_16073,h16073,True.intro⟩

theorem prime_40879 : Nat.Prime 40879 := by
  apply prime_of_checked 40879 6 [2,3,3,3,757] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 40879)^((40879-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 40879)^((40879-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h757 : (6 : ZMod 40879)^((40879-1)/757)≠1 := power_ne_one [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_757,h757,True.intro⟩

theorem prime_133347299 : Nat.Prime 133347299 := by
  apply prime_of_checked 133347299 6 [2,7,233,40879] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 133347299)^((133347299-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 133347299)^((133347299-1)/7)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (6 : ZMod 133347299)^((133347299-1)/233)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h40879 : (6 : ZMod 133347299)^((133347299-1)/40879)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_233,h233,prime_40879,h40879,True.intro⟩

theorem prime_495251868487 : Nat.Prime 495251868487 := by
  apply prime_of_checked 495251868487 5 [2,3,619,133347299] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 495251868487)^((495251868487-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 495251868487)^((495251868487-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h619 : (5 : ZMod 495251868487)^((495251868487-1)/619)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h133347299 : (5 : ZMod 495251868487)^((495251868487-1)/133347299)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_619,h619,prime_133347299,h133347299,True.intro⟩

theorem prime_19441 : Nat.Prime 19441 := by
  apply prime_of_checked 19441 13 [2,2,2,2,3,3,3,3,3,5] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 19441)^((19441-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 19441)^((19441-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 19441)^((19441-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,True.intro⟩

theorem prime_230837884807 : Nat.Prime 230837884807 := by
  apply prime_of_checked 230837884807 3 [2,3,383,5167,19441] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 230837884807)^((230837884807-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 230837884807)^((230837884807-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h383 : (3 : ZMod 230837884807)^((230837884807-1)/383)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5167 : (3 : ZMod 230837884807)^((230837884807-1)/5167)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19441 : (3 : ZMod 230837884807)^((230837884807-1)/19441)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_383,h383,prime_5167,h5167,prime_19441,h19441,True.intro⟩

theorem prime_54673 : Nat.Prime 54673 := by
  apply prime_of_checked 54673 5 [2,2,2,2,3,17,67] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 54673)^((54673-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 54673)^((54673-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 54673)^((54673-1)/17)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 54673)^((54673-1)/67)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_17,h17,prime_67,h67,True.intro⟩

end A154258.FourthWindowPrimes
