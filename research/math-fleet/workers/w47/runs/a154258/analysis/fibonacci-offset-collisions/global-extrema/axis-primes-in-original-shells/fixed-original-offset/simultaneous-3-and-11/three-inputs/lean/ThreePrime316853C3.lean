import Mathlib
import ThreePrime316853C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime1373 : Nat.Prime 1373 := by
  apply prime_of_checked 1373 2 [2,2,7,7,7] (by decide +kernel)
  · exact @power_one 1373 2 (1373-1) [false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1373)^((1373-1)/2) ≠ 1 :=
      @power_ne_one 1373 2 ((1373-1)/2) [false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1373)^((1373-1)/7) ≠ 1 :=
      @power_ne_one 1373 2 ((1373-1)/7) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime7,h7,prime7,h7,True.intro⟩

theorem prime1399 : Nat.Prime 1399 := by
  apply prime_of_checked 1399 13 [2,3,233] (by decide +kernel)
  · exact @power_one 1399 13 (1399-1) [false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 1399)^((1399-1)/2) ≠ 1 :=
      @power_ne_one 1399 13 ((1399-1)/2) [true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 1399)^((1399-1)/3) ≠ 1 :=
      @power_ne_one 1399 13 ((1399-1)/3) [false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h233 : (13 : ZMod 1399)^((1399-1)/233) ≠ 1 :=
      @power_ne_one 1399 13 ((1399-1)/233) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime233,h233,True.intro⟩

theorem prime1409 : Nat.Prime 1409 := by
  apply prime_of_checked 1409 3 [2,2,2,2,2,2,2,11] (by decide +kernel)
  · exact @power_one 1409 3 (1409-1) [false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1409)^((1409-1)/2) ≠ 1 :=
      @power_ne_one 1409 3 ((1409-1)/2) [false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 1409)^((1409-1)/11) ≠ 1 :=
      @power_ne_one 1409 3 ((1409-1)/11) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,True.intro⟩

theorem prime1429 : Nat.Prime 1429 := by
  apply prime_of_checked 1429 6 [2,2,3,7,17] (by decide +kernel)
  · exact @power_one 1429 6 (1429-1) [false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1429)^((1429-1)/2) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/2) [false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1429)^((1429-1)/3) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/3) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1429)^((1429-1)/7) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/7) [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 1429)^((1429-1)/17) ≠ 1 :=
      @power_ne_one 1429 6 ((1429-1)/17) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime17,h17,True.intro⟩

theorem prime1439 : Nat.Prime 1439 := by
  apply prime_of_checked 1439 7 [2,719] (by decide +kernel)
  · exact @power_one 1439 7 (1439-1) [false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1439)^((1439-1)/2) ≠ 1 :=
      @power_ne_one 1439 7 ((1439-1)/2) [true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h719 : (7 : ZMod 1439)^((1439-1)/719) ≠ 1 :=
      @power_ne_one 1439 7 ((1439-1)/719) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime719,h719,True.intro⟩

theorem prime1511 : Nat.Prime 1511 := by
  apply prime_of_checked 1511 11 [2,5,151] (by decide +kernel)
  · exact @power_one 1511 11 (1511-1) [false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1511)^((1511-1)/2) ≠ 1 :=
      @power_ne_one 1511 11 ((1511-1)/2) [true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1511)^((1511-1)/5) ≠ 1 :=
      @power_ne_one 1511 11 ((1511-1)/5) [false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (11 : ZMod 1511)^((1511-1)/151) ≠ 1 :=
      @power_ne_one 1511 11 ((1511-1)/151) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime151,h151,True.intro⟩

theorem prime1543 : Nat.Prime 1543 := by
  apply prime_of_checked 1543 5 [2,3,257] (by decide +kernel)
  · exact @power_one 1543 5 (1543-1) [false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1543)^((1543-1)/2) ≠ 1 :=
      @power_ne_one 1543 5 ((1543-1)/2) [true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1543)^((1543-1)/3) ≠ 1 :=
      @power_ne_one 1543 5 ((1543-1)/3) [false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h257 : (5 : ZMod 1543)^((1543-1)/257) ≠ 1 :=
      @power_ne_one 1543 5 ((1543-1)/257) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime257,h257,True.intro⟩

theorem prime1601 : Nat.Prime 1601 := by
  apply prime_of_checked 1601 3 [2,2,2,2,2,2,5,5] (by decide +kernel)
  · exact @power_one 1601 3 (1601-1) [false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1601)^((1601-1)/2) ≠ 1 :=
      @power_ne_one 1601 3 ((1601-1)/2) [false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1601)^((1601-1)/5) ≠ 1 :=
      @power_ne_one 1601 3 ((1601-1)/5) [false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,True.intro⟩

theorem prime1619 : Nat.Prime 1619 := by
  apply prime_of_checked 1619 2 [2,809] (by decide +kernel)
  · exact @power_one 1619 2 (1619-1) [false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1619)^((1619-1)/2) ≠ 1 :=
      @power_ne_one 1619 2 ((1619-1)/2) [true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h809 : (2 : ZMod 1619)^((1619-1)/809) ≠ 1 :=
      @power_ne_one 1619 2 ((1619-1)/809) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime809,h809,True.intro⟩

theorem prime1627 : Nat.Prime 1627 := by
  apply prime_of_checked 1627 3 [2,3,271] (by decide +kernel)
  · exact @power_one 1627 3 (1627-1) [false,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1627)^((1627-1)/2) ≠ 1 :=
      @power_ne_one 1627 3 ((1627-1)/2) [true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1627)^((1627-1)/3) ≠ 1 :=
      @power_ne_one 1627 3 ((1627-1)/3) [false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (3 : ZMod 1627)^((1627-1)/271) ≠ 1 :=
      @power_ne_one 1627 3 ((1627-1)/271) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime271,h271,True.intro⟩

theorem prime1637 : Nat.Prime 1637 := by
  apply prime_of_checked 1637 2 [2,2,409] (by decide +kernel)
  · exact @power_one 1637 2 (1637-1) [false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1637)^((1637-1)/2) ≠ 1 :=
      @power_ne_one 1637 2 ((1637-1)/2) [false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h409 : (2 : ZMod 1637)^((1637-1)/409) ≠ 1 :=
      @power_ne_one 1637 2 ((1637-1)/409) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime409,h409,True.intro⟩

theorem prime1663 : Nat.Prime 1663 := by
  apply prime_of_checked 1663 3 [2,3,277] (by decide +kernel)
  · exact @power_one 1663 3 (1663-1) [false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1663)^((1663-1)/2) ≠ 1 :=
      @power_ne_one 1663 3 ((1663-1)/2) [true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1663)^((1663-1)/3) ≠ 1 :=
      @power_ne_one 1663 3 ((1663-1)/3) [false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (3 : ZMod 1663)^((1663-1)/277) ≠ 1 :=
      @power_ne_one 1663 3 ((1663-1)/277) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime277,h277,True.intro⟩

theorem prime1753 : Nat.Prime 1753 := by
  apply prime_of_checked 1753 7 [2,2,2,3,73] (by decide +kernel)
  · exact @power_one 1753 7 (1753-1) [false,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1753)^((1753-1)/2) ≠ 1 :=
      @power_ne_one 1753 7 ((1753-1)/2) [false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1753)^((1753-1)/3) ≠ 1 :=
      @power_ne_one 1753 7 ((1753-1)/3) [false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (7 : ZMod 1753)^((1753-1)/73) ≠ 1 :=
      @power_ne_one 1753 7 ((1753-1)/73) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime73,h73,True.intro⟩

theorem prime1759 : Nat.Prime 1759 := by
  apply prime_of_checked 1759 6 [2,3,293] (by decide +kernel)
  · exact @power_one 1759 6 (1759-1) [false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1759)^((1759-1)/2) ≠ 1 :=
      @power_ne_one 1759 6 ((1759-1)/2) [true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1759)^((1759-1)/3) ≠ 1 :=
      @power_ne_one 1759 6 ((1759-1)/3) [false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (6 : ZMod 1759)^((1759-1)/293) ≠ 1 :=
      @power_ne_one 1759 6 ((1759-1)/293) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime293,h293,True.intro⟩

theorem prime1783 : Nat.Prime 1783 := by
  apply prime_of_checked 1783 10 [2,3,3,3,3,11] (by decide +kernel)
  · exact @power_one 1783 10 (1783-1) [false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1783)^((1783-1)/2) ≠ 1 :=
      @power_ne_one 1783 10 ((1783-1)/2) [true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1783)^((1783-1)/3) ≠ 1 :=
      @power_ne_one 1783 10 ((1783-1)/3) [false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 1783)^((1783-1)/11) ≠ 1 :=
      @power_ne_one 1783 10 ((1783-1)/11) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

theorem prime1847 : Nat.Prime 1847 := by
  apply prime_of_checked 1847 5 [2,13,71] (by decide +kernel)
  · exact @power_one 1847 5 (1847-1) [false,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1847)^((1847-1)/2) ≠ 1 :=
      @power_ne_one 1847 5 ((1847-1)/2) [true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 1847)^((1847-1)/13) ≠ 1 :=
      @power_ne_one 1847 5 ((1847-1)/13) [false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 1847)^((1847-1)/71) ≠ 1 :=
      @power_ne_one 1847 5 ((1847-1)/71) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime71,h71,True.intro⟩

theorem prime1861 : Nat.Prime 1861 := by
  apply prime_of_checked 1861 2 [2,2,3,5,31] (by decide +kernel)
  · exact @power_one 1861 2 (1861-1) [false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1861)^((1861-1)/2) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/2) [false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1861)^((1861-1)/3) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/3) [false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1861)^((1861-1)/5) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/5) [false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 1861)^((1861-1)/31) ≠ 1 :=
      @power_ne_one 1861 2 ((1861-1)/31) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime31,h31,True.intro⟩

theorem prime1879 : Nat.Prime 1879 := by
  apply prime_of_checked 1879 6 [2,3,313] (by decide +kernel)
  · exact @power_one 1879 6 (1879-1) [false,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1879)^((1879-1)/2) ≠ 1 :=
      @power_ne_one 1879 6 ((1879-1)/2) [true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1879)^((1879-1)/3) ≠ 1 :=
      @power_ne_one 1879 6 ((1879-1)/3) [false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (6 : ZMod 1879)^((1879-1)/313) ≠ 1 :=
      @power_ne_one 1879 6 ((1879-1)/313) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime313,h313,True.intro⟩

theorem prime1949 : Nat.Prime 1949 := by
  apply prime_of_checked 1949 2 [2,2,487] (by decide +kernel)
  · exact @power_one 1949 2 (1949-1) [false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1949)^((1949-1)/2) ≠ 1 :=
      @power_ne_one 1949 2 ((1949-1)/2) [false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h487 : (2 : ZMod 1949)^((1949-1)/487) ≠ 1 :=
      @power_ne_one 1949 2 ((1949-1)/487) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime487,h487,True.intro⟩

theorem prime1993 : Nat.Prime 1993 := by
  apply prime_of_checked 1993 5 [2,2,2,3,83] (by decide +kernel)
  · exact @power_one 1993 5 (1993-1) [false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1993)^((1993-1)/2) ≠ 1 :=
      @power_ne_one 1993 5 ((1993-1)/2) [false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1993)^((1993-1)/3) ≠ 1 :=
      @power_ne_one 1993 5 ((1993-1)/3) [false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (5 : ZMod 1993)^((1993-1)/83) ≠ 1 :=
      @power_ne_one 1993 5 ((1993-1)/83) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime83,h83,True.intro⟩

theorem prime2063 : Nat.Prime 2063 := by
  apply prime_of_checked 2063 5 [2,1031] (by decide +kernel)
  · exact @power_one 2063 5 (2063-1) [false,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2063)^((2063-1)/2) ≠ 1 :=
      @power_ne_one 2063 5 ((2063-1)/2) [true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1031 : (5 : ZMod 2063)^((2063-1)/1031) ≠ 1 :=
      @power_ne_one 2063 5 ((2063-1)/1031) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1031,h1031,True.intro⟩

theorem prime2099 : Nat.Prime 2099 := by
  apply prime_of_checked 2099 2 [2,1049] (by decide +kernel)
  · exact @power_one 2099 2 (2099-1) [false,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2099)^((2099-1)/2) ≠ 1 :=
      @power_ne_one 2099 2 ((2099-1)/2) [true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1049 : (2 : ZMod 2099)^((2099-1)/1049) ≠ 1 :=
      @power_ne_one 2099 2 ((2099-1)/1049) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1049,h1049,True.intro⟩

theorem prime2129 : Nat.Prime 2129 := by
  apply prime_of_checked 2129 3 [2,2,2,2,7,19] (by decide +kernel)
  · exact @power_one 2129 3 (2129-1) [false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2129)^((2129-1)/2) ≠ 1 :=
      @power_ne_one 2129 3 ((2129-1)/2) [false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2129)^((2129-1)/7) ≠ 1 :=
      @power_ne_one 2129 3 ((2129-1)/7) [false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 2129)^((2129-1)/19) ≠ 1 :=
      @power_ne_one 2129 3 ((2129-1)/19) [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime19,h19,True.intro⟩

theorem prime2131 : Nat.Prime 2131 := by
  apply prime_of_checked 2131 2 [2,3,5,71] (by decide +kernel)
  · exact @power_one 2131 2 (2131-1) [false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2131)^((2131-1)/2) ≠ 1 :=
      @power_ne_one 2131 2 ((2131-1)/2) [true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2131)^((2131-1)/3) ≠ 1 :=
      @power_ne_one 2131 2 ((2131-1)/3) [false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2131)^((2131-1)/5) ≠ 1 :=
      @power_ne_one 2131 2 ((2131-1)/5) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2131)^((2131-1)/71) ≠ 1 :=
      @power_ne_one 2131 2 ((2131-1)/71) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime71,h71,True.intro⟩

theorem prime2153 : Nat.Prime 2153 := by
  apply prime_of_checked 2153 3 [2,2,2,269] (by decide +kernel)
  · exact @power_one 2153 3 (2153-1) [false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2153)^((2153-1)/2) ≠ 1 :=
      @power_ne_one 2153 3 ((2153-1)/2) [false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (3 : ZMod 2153)^((2153-1)/269) ≠ 1 :=
      @power_ne_one 2153 3 ((2153-1)/269) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime269,h269,True.intro⟩

theorem prime2339 : Nat.Prime 2339 := by
  apply prime_of_checked 2339 2 [2,7,167] (by decide +kernel)
  · exact @power_one 2339 2 (2339-1) [false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2339)^((2339-1)/2) ≠ 1 :=
      @power_ne_one 2339 2 ((2339-1)/2) [true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2339)^((2339-1)/7) ≠ 1 :=
      @power_ne_one 2339 2 ((2339-1)/7) [false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 2339)^((2339-1)/167) ≠ 1 :=
      @power_ne_one 2339 2 ((2339-1)/167) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime167,h167,True.intro⟩

theorem prime2347 : Nat.Prime 2347 := by
  apply prime_of_checked 2347 3 [2,3,17,23] (by decide +kernel)
  · exact @power_one 2347 3 (2347-1) [false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2347)^((2347-1)/2) ≠ 1 :=
      @power_ne_one 2347 3 ((2347-1)/2) [true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2347)^((2347-1)/3) ≠ 1 :=
      @power_ne_one 2347 3 ((2347-1)/3) [false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2347)^((2347-1)/17) ≠ 1 :=
      @power_ne_one 2347 3 ((2347-1)/17) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 2347)^((2347-1)/23) ≠ 1 :=
      @power_ne_one 2347 3 ((2347-1)/23) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime23,h23,True.intro⟩

theorem prime2389 : Nat.Prime 2389 := by
  apply prime_of_checked 2389 2 [2,2,3,199] (by decide +kernel)
  · exact @power_one 2389 2 (2389-1) [false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2389)^((2389-1)/2) ≠ 1 :=
      @power_ne_one 2389 2 ((2389-1)/2) [false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2389)^((2389-1)/3) ≠ 1 :=
      @power_ne_one 2389 2 ((2389-1)/3) [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 2389)^((2389-1)/199) ≠ 1 :=
      @power_ne_one 2389 2 ((2389-1)/199) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime199,h199,True.intro⟩

theorem prime2473 : Nat.Prime 2473 := by
  apply prime_of_checked 2473 5 [2,2,2,3,103] (by decide +kernel)
  · exact @power_one 2473 5 (2473-1) [false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2473)^((2473-1)/2) ≠ 1 :=
      @power_ne_one 2473 5 ((2473-1)/2) [false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2473)^((2473-1)/3) ≠ 1 :=
      @power_ne_one 2473 5 ((2473-1)/3) [false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 2473)^((2473-1)/103) ≠ 1 :=
      @power_ne_one 2473 5 ((2473-1)/103) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime103,h103,True.intro⟩

theorem prime2549 : Nat.Prime 2549 := by
  apply prime_of_checked 2549 2 [2,2,7,7,13] (by decide +kernel)
  · exact @power_one 2549 2 (2549-1) [false,false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2549)^((2549-1)/2) ≠ 1 :=
      @power_ne_one 2549 2 ((2549-1)/2) [false,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2549)^((2549-1)/7) ≠ 1 :=
      @power_ne_one 2549 2 ((2549-1)/7) [false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2549)^((2549-1)/13) ≠ 1 :=
      @power_ne_one 2549 2 ((2549-1)/13) [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime7,h7,prime13,h13,True.intro⟩

theorem prime2609 : Nat.Prime 2609 := by
  apply prime_of_checked 2609 3 [2,2,2,2,163] (by decide +kernel)
  · exact @power_one 2609 3 (2609-1) [false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2609)^((2609-1)/2) ≠ 1 :=
      @power_ne_one 2609 3 ((2609-1)/2) [false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (3 : ZMod 2609)^((2609-1)/163) ≠ 1 :=
      @power_ne_one 2609 3 ((2609-1)/163) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime163,h163,True.intro⟩

theorem prime2693 : Nat.Prime 2693 := by
  apply prime_of_checked 2693 2 [2,2,673] (by decide +kernel)
  · exact @power_one 2693 2 (2693-1) [false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2693)^((2693-1)/2) ≠ 1 :=
      @power_ne_one 2693 2 ((2693-1)/2) [false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h673 : (2 : ZMod 2693)^((2693-1)/673) ≠ 1 :=
      @power_ne_one 2693 2 ((2693-1)/673) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime673,h673,True.intro⟩

theorem prime2789 : Nat.Prime 2789 := by
  apply prime_of_checked 2789 2 [2,2,17,41] (by decide +kernel)
  · exact @power_one 2789 2 (2789-1) [false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2789)^((2789-1)/2) ≠ 1 :=
      @power_ne_one 2789 2 ((2789-1)/2) [false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2789)^((2789-1)/17) ≠ 1 :=
      @power_ne_one 2789 2 ((2789-1)/17) [false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 2789)^((2789-1)/41) ≠ 1 :=
      @power_ne_one 2789 2 ((2789-1)/41) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime17,h17,prime41,h41,True.intro⟩

theorem prime2797 : Nat.Prime 2797 := by
  apply prime_of_checked 2797 2 [2,2,3,233] (by decide +kernel)
  · exact @power_one 2797 2 (2797-1) [false,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2797)^((2797-1)/2) ≠ 1 :=
      @power_ne_one 2797 2 ((2797-1)/2) [false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2797)^((2797-1)/3) ≠ 1 :=
      @power_ne_one 2797 2 ((2797-1)/3) [false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h233 : (2 : ZMod 2797)^((2797-1)/233) ≠ 1 :=
      @power_ne_one 2797 2 ((2797-1)/233) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime233,h233,True.intro⟩

theorem prime2819 : Nat.Prime 2819 := by
  apply prime_of_checked 2819 2 [2,1409] (by decide +kernel)
  · exact @power_one 2819 2 (2819-1) [false,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2819)^((2819-1)/2) ≠ 1 :=
      @power_ne_one 2819 2 ((2819-1)/2) [true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1409 : (2 : ZMod 2819)^((2819-1)/1409) ≠ 1 :=
      @power_ne_one 2819 2 ((2819-1)/1409) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1409,h1409,True.intro⟩

theorem prime2879 : Nat.Prime 2879 := by
  apply prime_of_checked 2879 7 [2,1439] (by decide +kernel)
  · exact @power_one 2879 7 (2879-1) [false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2879)^((2879-1)/2) ≠ 1 :=
      @power_ne_one 2879 7 ((2879-1)/2) [true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1439 : (7 : ZMod 2879)^((2879-1)/1439) ≠ 1 :=
      @power_ne_one 2879 7 ((2879-1)/1439) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1439,h1439,True.intro⟩

theorem prime2927 : Nat.Prime 2927 := by
  apply prime_of_checked 2927 5 [2,7,11,19] (by decide +kernel)
  · exact @power_one 2927 5 (2927-1) [false,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2927)^((2927-1)/2) ≠ 1 :=
      @power_ne_one 2927 5 ((2927-1)/2) [true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2927)^((2927-1)/7) ≠ 1 :=
      @power_ne_one 2927 5 ((2927-1)/7) [false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2927)^((2927-1)/11) ≠ 1 :=
      @power_ne_one 2927 5 ((2927-1)/11) [false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 2927)^((2927-1)/19) ≠ 1 :=
      @power_ne_one 2927 5 ((2927-1)/19) [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime11,h11,prime19,h19,True.intro⟩

theorem prime3137 : Nat.Prime 3137 := by
  apply prime_of_checked 3137 3 [2,2,2,2,2,2,7,7] (by decide +kernel)
  · exact @power_one 3137 3 (3137-1) [false,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3137)^((3137-1)/2) ≠ 1 :=
      @power_ne_one 3137 3 ((3137-1)/2) [false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 3137)^((3137-1)/7) ≠ 1 :=
      @power_ne_one 3137 3 ((3137-1)/7) [false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime7,h7,True.intro⟩

theorem prime3203 : Nat.Prime 3203 := by
  apply prime_of_checked 3203 2 [2,1601] (by decide +kernel)
  · exact @power_one 3203 2 (3203-1) [false,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3203)^((3203-1)/2) ≠ 1 :=
      @power_ne_one 3203 2 ((3203-1)/2) [true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1601 : (2 : ZMod 3203)^((3203-1)/1601) ≠ 1 :=
      @power_ne_one 3203 2 ((3203-1)/1601) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1601,h1601,True.intro⟩

theorem prime3253 : Nat.Prime 3253 := by
  apply prime_of_checked 3253 2 [2,2,3,271] (by decide +kernel)
  · exact @power_one 3253 2 (3253-1) [false,false,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3253)^((3253-1)/2) ≠ 1 :=
      @power_ne_one 3253 2 ((3253-1)/2) [false,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3253)^((3253-1)/3) ≠ 1 :=
      @power_ne_one 3253 2 ((3253-1)/3) [false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (2 : ZMod 3253)^((3253-1)/271) ≠ 1 :=
      @power_ne_one 3253 2 ((3253-1)/271) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime271,h271,True.intro⟩

end A154258.ThreePrime316853
