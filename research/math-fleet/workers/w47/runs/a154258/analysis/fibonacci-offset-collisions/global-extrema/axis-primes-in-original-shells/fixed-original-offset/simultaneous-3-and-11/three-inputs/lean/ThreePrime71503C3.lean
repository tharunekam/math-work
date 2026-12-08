import Mathlib
import ThreePrime71503C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime1439 : Nat.Prime 1439 := by
  apply prime_of_checked 1439 7 [2,719] (by decide +kernel)
  · exact @power_one 1439 7 (1439-1) [false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1439)^((1439-1)/2) ≠ 1 :=
      @power_ne_one 1439 7 ((1439-1)/2) [true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h719 : (7 : ZMod 1439)^((1439-1)/719) ≠ 1 :=
      @power_ne_one 1439 7 ((1439-1)/719) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime719,h719,True.intro⟩

theorem prime1451 : Nat.Prime 1451 := by
  apply prime_of_checked 1451 2 [2,5,5,29] (by decide +kernel)
  · exact @power_one 1451 2 (1451-1) [false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1451)^((1451-1)/2) ≠ 1 :=
      @power_ne_one 1451 2 ((1451-1)/2) [true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1451)^((1451-1)/5) ≠ 1 :=
      @power_ne_one 1451 2 ((1451-1)/5) [false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 1451)^((1451-1)/29) ≠ 1 :=
      @power_ne_one 1451 2 ((1451-1)/29) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime29,h29,True.intro⟩

theorem prime1453 : Nat.Prime 1453 := by
  apply prime_of_checked 1453 2 [2,2,3,11,11] (by decide +kernel)
  · exact @power_one 1453 2 (1453-1) [false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1453)^((1453-1)/2) ≠ 1 :=
      @power_ne_one 1453 2 ((1453-1)/2) [false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1453)^((1453-1)/3) ≠ 1 :=
      @power_ne_one 1453 2 ((1453-1)/3) [false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1453)^((1453-1)/11) ≠ 1 :=
      @power_ne_one 1453 2 ((1453-1)/11) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime11,h11,True.intro⟩

theorem prime1481 : Nat.Prime 1481 := by
  apply prime_of_checked 1481 3 [2,2,2,5,37] (by decide +kernel)
  · exact @power_one 1481 3 (1481-1) [false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1481)^((1481-1)/2) ≠ 1 :=
      @power_ne_one 1481 3 ((1481-1)/2) [false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1481)^((1481-1)/5) ≠ 1 :=
      @power_ne_one 1481 3 ((1481-1)/5) [false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 1481)^((1481-1)/37) ≠ 1 :=
      @power_ne_one 1481 3 ((1481-1)/37) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime37,h37,True.intro⟩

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

theorem prime1549 : Nat.Prime 1549 := by
  apply prime_of_checked 1549 2 [2,2,3,3,43] (by decide +kernel)
  · exact @power_one 1549 2 (1549-1) [false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1549)^((1549-1)/2) ≠ 1 :=
      @power_ne_one 1549 2 ((1549-1)/2) [false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1549)^((1549-1)/3) ≠ 1 :=
      @power_ne_one 1549 2 ((1549-1)/3) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 1549)^((1549-1)/43) ≠ 1 :=
      @power_ne_one 1549 2 ((1549-1)/43) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime43,h43,True.intro⟩

theorem prime1571 : Nat.Prime 1571 := by
  apply prime_of_checked 1571 2 [2,5,157] (by decide +kernel)
  · exact @power_one 1571 2 (1571-1) [false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1571)^((1571-1)/2) ≠ 1 :=
      @power_ne_one 1571 2 ((1571-1)/2) [true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1571)^((1571-1)/5) ≠ 1 :=
      @power_ne_one 1571 2 ((1571-1)/5) [false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (2 : ZMod 1571)^((1571-1)/157) ≠ 1 :=
      @power_ne_one 1571 2 ((1571-1)/157) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime157,h157,True.intro⟩

theorem prime1597 : Nat.Prime 1597 := by
  apply prime_of_checked 1597 11 [2,2,3,7,19] (by decide +kernel)
  · exact @power_one 1597 11 (1597-1) [false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1597)^((1597-1)/2) ≠ 1 :=
      @power_ne_one 1597 11 ((1597-1)/2) [false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1597)^((1597-1)/3) ≠ 1 :=
      @power_ne_one 1597 11 ((1597-1)/3) [false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 1597)^((1597-1)/7) ≠ 1 :=
      @power_ne_one 1597 11 ((1597-1)/7) [false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 1597)^((1597-1)/19) ≠ 1 :=
      @power_ne_one 1597 11 ((1597-1)/19) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime19,h19,True.intro⟩

theorem prime1621 : Nat.Prime 1621 := by
  apply prime_of_checked 1621 2 [2,2,3,3,3,3,5] (by decide +kernel)
  · exact @power_one 1621 2 (1621-1) [false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1621)^((1621-1)/2) ≠ 1 :=
      @power_ne_one 1621 2 ((1621-1)/2) [false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1621)^((1621-1)/3) ≠ 1 :=
      @power_ne_one 1621 2 ((1621-1)/3) [false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1621)^((1621-1)/5) ≠ 1 :=
      @power_ne_one 1621 2 ((1621-1)/5) [false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,True.intro⟩

theorem prime1693 : Nat.Prime 1693 := by
  apply prime_of_checked 1693 2 [2,2,3,3,47] (by decide +kernel)
  · exact @power_one 1693 2 (1693-1) [false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1693)^((1693-1)/2) ≠ 1 :=
      @power_ne_one 1693 2 ((1693-1)/2) [false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1693)^((1693-1)/3) ≠ 1 :=
      @power_ne_one 1693 2 ((1693-1)/3) [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 1693)^((1693-1)/47) ≠ 1 :=
      @power_ne_one 1693 2 ((1693-1)/47) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime47,h47,True.intro⟩

theorem prime1699 : Nat.Prime 1699 := by
  apply prime_of_checked 1699 3 [2,3,283] (by decide +kernel)
  · exact @power_one 1699 3 (1699-1) [false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1699)^((1699-1)/2) ≠ 1 :=
      @power_ne_one 1699 3 ((1699-1)/2) [true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1699)^((1699-1)/3) ≠ 1 :=
      @power_ne_one 1699 3 ((1699-1)/3) [false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (3 : ZMod 1699)^((1699-1)/283) ≠ 1 :=
      @power_ne_one 1699 3 ((1699-1)/283) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime283,h283,True.intro⟩

theorem prime1741 : Nat.Prime 1741 := by
  apply prime_of_checked 1741 2 [2,2,3,5,29] (by decide +kernel)
  · exact @power_one 1741 2 (1741-1) [false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1741)^((1741-1)/2) ≠ 1 :=
      @power_ne_one 1741 2 ((1741-1)/2) [false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1741)^((1741-1)/3) ≠ 1 :=
      @power_ne_one 1741 2 ((1741-1)/3) [false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1741)^((1741-1)/5) ≠ 1 :=
      @power_ne_one 1741 2 ((1741-1)/5) [false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 1741)^((1741-1)/29) ≠ 1 :=
      @power_ne_one 1741 2 ((1741-1)/29) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime29,h29,True.intro⟩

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

theorem prime1873 : Nat.Prime 1873 := by
  apply prime_of_checked 1873 10 [2,2,2,2,3,3,13] (by decide +kernel)
  · exact @power_one 1873 10 (1873-1) [false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1873)^((1873-1)/2) ≠ 1 :=
      @power_ne_one 1873 10 ((1873-1)/2) [false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1873)^((1873-1)/3) ≠ 1 :=
      @power_ne_one 1873 10 ((1873-1)/3) [false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 1873)^((1873-1)/13) ≠ 1 :=
      @power_ne_one 1873 10 ((1873-1)/13) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime13,h13,True.intro⟩

theorem prime2063 : Nat.Prime 2063 := by
  apply prime_of_checked 2063 5 [2,1031] (by decide +kernel)
  · exact @power_one 2063 5 (2063-1) [false,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2063)^((2063-1)/2) ≠ 1 :=
      @power_ne_one 2063 5 ((2063-1)/2) [true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1031 : (5 : ZMod 2063)^((2063-1)/1031) ≠ 1 :=
      @power_ne_one 2063 5 ((2063-1)/1031) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1031,h1031,True.intro⟩

theorem prime2069 : Nat.Prime 2069 := by
  apply prime_of_checked 2069 2 [2,2,11,47] (by decide +kernel)
  · exact @power_one 2069 2 (2069-1) [false,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2069)^((2069-1)/2) ≠ 1 :=
      @power_ne_one 2069 2 ((2069-1)/2) [false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2069)^((2069-1)/11) ≠ 1 :=
      @power_ne_one 2069 2 ((2069-1)/11) [false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2069)^((2069-1)/47) ≠ 1 :=
      @power_ne_one 2069 2 ((2069-1)/47) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime47,h47,True.intro⟩

theorem prime2099 : Nat.Prime 2099 := by
  apply prime_of_checked 2099 2 [2,1049] (by decide +kernel)
  · exact @power_one 2099 2 (2099-1) [false,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2099)^((2099-1)/2) ≠ 1 :=
      @power_ne_one 2099 2 ((2099-1)/2) [true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1049 : (2 : ZMod 2099)^((2099-1)/1049) ≠ 1 :=
      @power_ne_one 2099 2 ((2099-1)/1049) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1049,h1049,True.intro⟩

theorem prime2111 : Nat.Prime 2111 := by
  apply prime_of_checked 2111 7 [2,5,211] (by decide +kernel)
  · exact @power_one 2111 7 (2111-1) [false,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2111)^((2111-1)/2) ≠ 1 :=
      @power_ne_one 2111 7 ((2111-1)/2) [true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2111)^((2111-1)/5) ≠ 1 :=
      @power_ne_one 2111 7 ((2111-1)/5) [false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h211 : (7 : ZMod 2111)^((2111-1)/211) ≠ 1 :=
      @power_ne_one 2111 7 ((2111-1)/211) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime211,h211,True.intro⟩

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

theorem prime2203 : Nat.Prime 2203 := by
  apply prime_of_checked 2203 5 [2,3,367] (by decide +kernel)
  · exact @power_one 2203 5 (2203-1) [false,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2203)^((2203-1)/2) ≠ 1 :=
      @power_ne_one 2203 5 ((2203-1)/2) [true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2203)^((2203-1)/3) ≠ 1 :=
      @power_ne_one 2203 5 ((2203-1)/3) [false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h367 : (5 : ZMod 2203)^((2203-1)/367) ≠ 1 :=
      @power_ne_one 2203 5 ((2203-1)/367) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime367,h367,True.intro⟩

theorem prime2221 : Nat.Prime 2221 := by
  apply prime_of_checked 2221 2 [2,2,3,5,37] (by decide +kernel)
  · exact @power_one 2221 2 (2221-1) [false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2221)^((2221-1)/2) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/2) [false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2221)^((2221-1)/3) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/3) [false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2221)^((2221-1)/5) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/5) [false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2221)^((2221-1)/37) ≠ 1 :=
      @power_ne_one 2221 2 ((2221-1)/37) [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime37,h37,True.intro⟩

theorem prime2239 : Nat.Prime 2239 := by
  apply prime_of_checked 2239 3 [2,3,373] (by decide +kernel)
  · exact @power_one 2239 3 (2239-1) [false,true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2239)^((2239-1)/2) ≠ 1 :=
      @power_ne_one 2239 3 ((2239-1)/2) [true,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2239)^((2239-1)/3) ≠ 1 :=
      @power_ne_one 2239 3 ((2239-1)/3) [false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h373 : (3 : ZMod 2239)^((2239-1)/373) ≠ 1 :=
      @power_ne_one 2239 3 ((2239-1)/373) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime373,h373,True.intro⟩

theorem prime2267 : Nat.Prime 2267 := by
  apply prime_of_checked 2267 2 [2,11,103] (by decide +kernel)
  · exact @power_one 2267 2 (2267-1) [false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2267)^((2267-1)/2) ≠ 1 :=
      @power_ne_one 2267 2 ((2267-1)/2) [true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2267)^((2267-1)/11) ≠ 1 :=
      @power_ne_one 2267 2 ((2267-1)/11) [false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 2267)^((2267-1)/103) ≠ 1 :=
      @power_ne_one 2267 2 ((2267-1)/103) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime103,h103,True.intro⟩

theorem prime2287 : Nat.Prime 2287 := by
  apply prime_of_checked 2287 19 [2,3,3,127] (by decide +kernel)
  · exact @power_one 2287 19 (2287-1) [false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 2287)^((2287-1)/2) ≠ 1 :=
      @power_ne_one 2287 19 ((2287-1)/2) [true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 2287)^((2287-1)/3) ≠ 1 :=
      @power_ne_one 2287 19 ((2287-1)/3) [false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (19 : ZMod 2287)^((2287-1)/127) ≠ 1 :=
      @power_ne_one 2287 19 ((2287-1)/127) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime127,h127,True.intro⟩

theorem prime2297 : Nat.Prime 2297 := by
  apply prime_of_checked 2297 5 [2,2,2,7,41] (by decide +kernel)
  · exact @power_one 2297 5 (2297-1) [false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2297)^((2297-1)/2) ≠ 1 :=
      @power_ne_one 2297 5 ((2297-1)/2) [false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2297)^((2297-1)/7) ≠ 1 :=
      @power_ne_one 2297 5 ((2297-1)/7) [false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 2297)^((2297-1)/41) ≠ 1 :=
      @power_ne_one 2297 5 ((2297-1)/41) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime41,h41,True.intro⟩

theorem prime2399 : Nat.Prime 2399 := by
  apply prime_of_checked 2399 11 [2,11,109] (by decide +kernel)
  · exact @power_one 2399 11 (2399-1) [false,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 2399)^((2399-1)/2) ≠ 1 :=
      @power_ne_one 2399 11 ((2399-1)/2) [true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 2399)^((2399-1)/11) ≠ 1 :=
      @power_ne_one 2399 11 ((2399-1)/11) [false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (11 : ZMod 2399)^((2399-1)/109) ≠ 1 :=
      @power_ne_one 2399 11 ((2399-1)/109) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime109,h109,True.intro⟩

theorem prime2447 : Nat.Prime 2447 := by
  apply prime_of_checked 2447 5 [2,1223] (by decide +kernel)
  · exact @power_one 2447 5 (2447-1) [false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2447)^((2447-1)/2) ≠ 1 :=
      @power_ne_one 2447 5 ((2447-1)/2) [true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1223 : (5 : ZMod 2447)^((2447-1)/1223) ≠ 1 :=
      @power_ne_one 2447 5 ((2447-1)/1223) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1223,h1223,True.intro⟩

theorem prime2459 : Nat.Prime 2459 := by
  apply prime_of_checked 2459 2 [2,1229] (by decide +kernel)
  · exact @power_one 2459 2 (2459-1) [false,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2459)^((2459-1)/2) ≠ 1 :=
      @power_ne_one 2459 2 ((2459-1)/2) [true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1229 : (2 : ZMod 2459)^((2459-1)/1229) ≠ 1 :=
      @power_ne_one 2459 2 ((2459-1)/1229) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1229,h1229,True.intro⟩

theorem prime2503 : Nat.Prime 2503 := by
  apply prime_of_checked 2503 3 [2,3,3,139] (by decide +kernel)
  · exact @power_one 2503 3 (2503-1) [false,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2503)^((2503-1)/2) ≠ 1 :=
      @power_ne_one 2503 3 ((2503-1)/2) [true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2503)^((2503-1)/3) ≠ 1 :=
      @power_ne_one 2503 3 ((2503-1)/3) [false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 2503)^((2503-1)/139) ≠ 1 :=
      @power_ne_one 2503 3 ((2503-1)/139) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime139,h139,True.intro⟩

theorem prime2531 : Nat.Prime 2531 := by
  apply prime_of_checked 2531 2 [2,5,11,23] (by decide +kernel)
  · exact @power_one 2531 2 (2531-1) [false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2531)^((2531-1)/2) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/2) [true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2531)^((2531-1)/5) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/5) [false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2531)^((2531-1)/11) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/11) [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2531)^((2531-1)/23) ≠ 1 :=
      @power_ne_one 2531 2 ((2531-1)/23) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime23,h23,True.intro⟩

theorem prime2621 : Nat.Prime 2621 := by
  apply prime_of_checked 2621 2 [2,2,5,131] (by decide +kernel)
  · exact @power_one 2621 2 (2621-1) [false,false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2621)^((2621-1)/2) ≠ 1 :=
      @power_ne_one 2621 2 ((2621-1)/2) [false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2621)^((2621-1)/5) ≠ 1 :=
      @power_ne_one 2621 2 ((2621-1)/5) [false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (2 : ZMod 2621)^((2621-1)/131) ≠ 1 :=
      @power_ne_one 2621 2 ((2621-1)/131) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime131,h131,True.intro⟩

theorem prime2699 : Nat.Prime 2699 := by
  apply prime_of_checked 2699 2 [2,19,71] (by decide +kernel)
  · exact @power_one 2699 2 (2699-1) [false,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2699)^((2699-1)/2) ≠ 1 :=
      @power_ne_one 2699 2 ((2699-1)/2) [true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2699)^((2699-1)/19) ≠ 1 :=
      @power_ne_one 2699 2 ((2699-1)/19) [false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2699)^((2699-1)/71) ≠ 1 :=
      @power_ne_one 2699 2 ((2699-1)/71) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime71,h71,True.intro⟩

theorem prime2803 : Nat.Prime 2803 := by
  apply prime_of_checked 2803 2 [2,3,467] (by decide +kernel)
  · exact @power_one 2803 2 (2803-1) [false,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2803)^((2803-1)/2) ≠ 1 :=
      @power_ne_one 2803 2 ((2803-1)/2) [true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2803)^((2803-1)/3) ≠ 1 :=
      @power_ne_one 2803 2 ((2803-1)/3) [false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h467 : (2 : ZMod 2803)^((2803-1)/467) ≠ 1 :=
      @power_ne_one 2803 2 ((2803-1)/467) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime467,h467,True.intro⟩

theorem prime2843 : Nat.Prime 2843 := by
  apply prime_of_checked 2843 2 [2,7,7,29] (by decide +kernel)
  · exact @power_one 2843 2 (2843-1) [false,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2843)^((2843-1)/2) ≠ 1 :=
      @power_ne_one 2843 2 ((2843-1)/2) [true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2843)^((2843-1)/7) ≠ 1 :=
      @power_ne_one 2843 2 ((2843-1)/7) [false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 2843)^((2843-1)/29) ≠ 1 :=
      @power_ne_one 2843 2 ((2843-1)/29) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime29,h29,True.intro⟩

theorem prime2851 : Nat.Prime 2851 := by
  apply prime_of_checked 2851 2 [2,3,5,5,19] (by decide +kernel)
  · exact @power_one 2851 2 (2851-1) [false,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2851)^((2851-1)/2) ≠ 1 :=
      @power_ne_one 2851 2 ((2851-1)/2) [true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2851)^((2851-1)/3) ≠ 1 :=
      @power_ne_one 2851 2 ((2851-1)/3) [false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2851)^((2851-1)/5) ≠ 1 :=
      @power_ne_one 2851 2 ((2851-1)/5) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2851)^((2851-1)/19) ≠ 1 :=
      @power_ne_one 2851 2 ((2851-1)/19) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime19,h19,True.intro⟩

theorem prime2879 : Nat.Prime 2879 := by
  apply prime_of_checked 2879 7 [2,1439] (by decide +kernel)
  · exact @power_one 2879 7 (2879-1) [false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2879)^((2879-1)/2) ≠ 1 :=
      @power_ne_one 2879 7 ((2879-1)/2) [true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1439 : (7 : ZMod 2879)^((2879-1)/1439) ≠ 1 :=
      @power_ne_one 2879 7 ((2879-1)/1439) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1439,h1439,True.intro⟩

theorem prime2963 : Nat.Prime 2963 := by
  apply prime_of_checked 2963 2 [2,1481] (by decide +kernel)
  · exact @power_one 2963 2 (2963-1) [false,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2963)^((2963-1)/2) ≠ 1 :=
      @power_ne_one 2963 2 ((2963-1)/2) [true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1481 : (2 : ZMod 2963)^((2963-1)/1481) ≠ 1 :=
      @power_ne_one 2963 2 ((2963-1)/1481) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1481,h1481,True.intro⟩

theorem prime3023 : Nat.Prime 3023 := by
  apply prime_of_checked 3023 5 [2,1511] (by decide +kernel)
  · exact @power_one 3023 5 (3023-1) [false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3023)^((3023-1)/2) ≠ 1 :=
      @power_ne_one 3023 5 ((3023-1)/2) [true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (5 : ZMod 3023)^((3023-1)/1511) ≠ 1 :=
      @power_ne_one 3023 5 ((3023-1)/1511) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1511,h1511,True.intro⟩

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

theorem prime3313 : Nat.Prime 3313 := by
  apply prime_of_checked 3313 10 [2,2,2,2,3,3,23] (by decide +kernel)
  · exact @power_one 3313 10 (3313-1) [false,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 3313)^((3313-1)/2) ≠ 1 :=
      @power_ne_one 3313 10 ((3313-1)/2) [false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 3313)^((3313-1)/3) ≠ 1 :=
      @power_ne_one 3313 10 ((3313-1)/3) [false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (10 : ZMod 3313)^((3313-1)/23) ≠ 1 :=
      @power_ne_one 3313 10 ((3313-1)/23) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime23,h23,True.intro⟩

end A154258.ThreePrime71503
