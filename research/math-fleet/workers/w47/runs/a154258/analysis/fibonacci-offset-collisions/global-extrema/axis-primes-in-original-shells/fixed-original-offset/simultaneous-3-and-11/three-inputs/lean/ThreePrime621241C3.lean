import Mathlib
import ThreePrime621241C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime1489 : Nat.Prime 1489 := by
  apply prime_of_checked 1489 14 [2,2,2,2,3,31] (by decide +kernel)
  · exact @power_one 1489 14 (1489-1) [false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 1489)^((1489-1)/2) ≠ 1 :=
      @power_ne_one 1489 14 ((1489-1)/2) [false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 1489)^((1489-1)/3) ≠ 1 :=
      @power_ne_one 1489 14 ((1489-1)/3) [false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (14 : ZMod 1489)^((1489-1)/31) ≠ 1 :=
      @power_ne_one 1489 14 ((1489-1)/31) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime31,h31,True.intro⟩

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

theorem prime1553 : Nat.Prime 1553 := by
  apply prime_of_checked 1553 3 [2,2,2,2,97] (by decide +kernel)
  · exact @power_one 1553 3 (1553-1) [false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1553)^((1553-1)/2) ≠ 1 :=
      @power_ne_one 1553 3 ((1553-1)/2) [false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 1553)^((1553-1)/97) ≠ 1 :=
      @power_ne_one 1553 3 ((1553-1)/97) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime97,h97,True.intro⟩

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

theorem prime1607 : Nat.Prime 1607 := by
  apply prime_of_checked 1607 5 [2,11,73] (by decide +kernel)
  · exact @power_one 1607 5 (1607-1) [false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1607)^((1607-1)/2) ≠ 1 :=
      @power_ne_one 1607 5 ((1607-1)/2) [true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 1607)^((1607-1)/11) ≠ 1 :=
      @power_ne_one 1607 5 ((1607-1)/11) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 1607)^((1607-1)/73) ≠ 1 :=
      @power_ne_one 1607 5 ((1607-1)/73) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime73,h73,True.intro⟩

theorem prime1613 : Nat.Prime 1613 := by
  apply prime_of_checked 1613 3 [2,2,13,31] (by decide +kernel)
  · exact @power_one 1613 3 (1613-1) [false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1613)^((1613-1)/2) ≠ 1 :=
      @power_ne_one 1613 3 ((1613-1)/2) [false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 1613)^((1613-1)/13) ≠ 1 :=
      @power_ne_one 1613 3 ((1613-1)/13) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 1613)^((1613-1)/31) ≠ 1 :=
      @power_ne_one 1613 3 ((1613-1)/31) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime31,h31,True.intro⟩

theorem prime1723 : Nat.Prime 1723 := by
  apply prime_of_checked 1723 3 [2,3,7,41] (by decide +kernel)
  · exact @power_one 1723 3 (1723-1) [false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1723)^((1723-1)/2) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/2) [true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1723)^((1723-1)/3) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/3) [false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1723)^((1723-1)/7) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/7) [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 1723)^((1723-1)/41) ≠ 1 :=
      @power_ne_one 1723 3 ((1723-1)/41) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime41,h41,True.intro⟩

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

theorem prime1811 : Nat.Prime 1811 := by
  apply prime_of_checked 1811 6 [2,5,181] (by decide +kernel)
  · exact @power_one 1811 6 (1811-1) [false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1811)^((1811-1)/2) ≠ 1 :=
      @power_ne_one 1811 6 ((1811-1)/2) [true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1811)^((1811-1)/5) ≠ 1 :=
      @power_ne_one 1811 6 ((1811-1)/5) [false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (6 : ZMod 1811)^((1811-1)/181) ≠ 1 :=
      @power_ne_one 1811 6 ((1811-1)/181) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime181,h181,True.intro⟩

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

theorem prime1951 : Nat.Prime 1951 := by
  apply prime_of_checked 1951 3 [2,3,5,5,13] (by decide +kernel)
  · exact @power_one 1951 3 (1951-1) [false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1951)^((1951-1)/2) ≠ 1 :=
      @power_ne_one 1951 3 ((1951-1)/2) [true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1951)^((1951-1)/3) ≠ 1 :=
      @power_ne_one 1951 3 ((1951-1)/3) [false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1951)^((1951-1)/5) ≠ 1 :=
      @power_ne_one 1951 3 ((1951-1)/5) [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 1951)^((1951-1)/13) ≠ 1 :=
      @power_ne_one 1951 3 ((1951-1)/13) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime13,h13,True.intro⟩

theorem prime1987 : Nat.Prime 1987 := by
  apply prime_of_checked 1987 2 [2,3,331] (by decide +kernel)
  · exact @power_one 1987 2 (1987-1) [false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1987)^((1987-1)/2) ≠ 1 :=
      @power_ne_one 1987 2 ((1987-1)/2) [true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1987)^((1987-1)/3) ≠ 1 :=
      @power_ne_one 1987 2 ((1987-1)/3) [false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h331 : (2 : ZMod 1987)^((1987-1)/331) ≠ 1 :=
      @power_ne_one 1987 2 ((1987-1)/331) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime331,h331,True.intro⟩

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

theorem prime1999 : Nat.Prime 1999 := by
  apply prime_of_checked 1999 3 [2,3,3,3,37] (by decide +kernel)
  · exact @power_one 1999 3 (1999-1) [false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1999)^((1999-1)/2) ≠ 1 :=
      @power_ne_one 1999 3 ((1999-1)/2) [true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1999)^((1999-1)/3) ≠ 1 :=
      @power_ne_one 1999 3 ((1999-1)/3) [false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 1999)^((1999-1)/37) ≠ 1 :=
      @power_ne_one 1999 3 ((1999-1)/37) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime37,h37,True.intro⟩

theorem prime2081 : Nat.Prime 2081 := by
  apply prime_of_checked 2081 3 [2,2,2,2,2,5,13] (by decide +kernel)
  · exact @power_one 2081 3 (2081-1) [false,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2081)^((2081-1)/2) ≠ 1 :=
      @power_ne_one 2081 3 ((2081-1)/2) [false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2081)^((2081-1)/5) ≠ 1 :=
      @power_ne_one 2081 3 ((2081-1)/5) [false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2081)^((2081-1)/13) ≠ 1 :=
      @power_ne_one 2081 3 ((2081-1)/13) [false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime13,h13,True.intro⟩

theorem prime2087 : Nat.Prime 2087 := by
  apply prime_of_checked 2087 5 [2,7,149] (by decide +kernel)
  · exact @power_one 2087 5 (2087-1) [false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2087)^((2087-1)/2) ≠ 1 :=
      @power_ne_one 2087 5 ((2087-1)/2) [true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2087)^((2087-1)/7) ≠ 1 :=
      @power_ne_one 2087 5 ((2087-1)/7) [false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (5 : ZMod 2087)^((2087-1)/149) ≠ 1 :=
      @power_ne_one 2087 5 ((2087-1)/149) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime149,h149,True.intro⟩

theorem prime2281 : Nat.Prime 2281 := by
  apply prime_of_checked 2281 7 [2,2,2,3,5,19] (by decide +kernel)
  · exact @power_one 2281 7 (2281-1) [false,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2281)^((2281-1)/2) ≠ 1 :=
      @power_ne_one 2281 7 ((2281-1)/2) [false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2281)^((2281-1)/3) ≠ 1 :=
      @power_ne_one 2281 7 ((2281-1)/3) [false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2281)^((2281-1)/5) ≠ 1 :=
      @power_ne_one 2281 7 ((2281-1)/5) [false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 2281)^((2281-1)/19) ≠ 1 :=
      @power_ne_one 2281 7 ((2281-1)/19) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime19,h19,True.intro⟩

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

theorem prime2383 : Nat.Prime 2383 := by
  apply prime_of_checked 2383 5 [2,3,397] (by decide +kernel)
  · exact @power_one 2383 5 (2383-1) [false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2383)^((2383-1)/2) ≠ 1 :=
      @power_ne_one 2383 5 ((2383-1)/2) [true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2383)^((2383-1)/3) ≠ 1 :=
      @power_ne_one 2383 5 ((2383-1)/3) [false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h397 : (5 : ZMod 2383)^((2383-1)/397) ≠ 1 :=
      @power_ne_one 2383 5 ((2383-1)/397) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime397,h397,True.intro⟩

theorem prime2459 : Nat.Prime 2459 := by
  apply prime_of_checked 2459 2 [2,1229] (by decide +kernel)
  · exact @power_one 2459 2 (2459-1) [false,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2459)^((2459-1)/2) ≠ 1 :=
      @power_ne_one 2459 2 ((2459-1)/2) [true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1229 : (2 : ZMod 2459)^((2459-1)/1229) ≠ 1 :=
      @power_ne_one 2459 2 ((2459-1)/1229) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1229,h1229,True.intro⟩

theorem prime2557 : Nat.Prime 2557 := by
  apply prime_of_checked 2557 2 [2,2,3,3,71] (by decide +kernel)
  · exact @power_one 2557 2 (2557-1) [false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2557)^((2557-1)/2) ≠ 1 :=
      @power_ne_one 2557 2 ((2557-1)/2) [false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2557)^((2557-1)/3) ≠ 1 :=
      @power_ne_one 2557 2 ((2557-1)/3) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2557)^((2557-1)/71) ≠ 1 :=
      @power_ne_one 2557 2 ((2557-1)/71) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime71,h71,True.intro⟩

theorem prime2749 : Nat.Prime 2749 := by
  apply prime_of_checked 2749 6 [2,2,3,229] (by decide +kernel)
  · exact @power_one 2749 6 (2749-1) [false,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 2749)^((2749-1)/2) ≠ 1 :=
      @power_ne_one 2749 6 ((2749-1)/2) [false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2749)^((2749-1)/3) ≠ 1 :=
      @power_ne_one 2749 6 ((2749-1)/3) [false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (6 : ZMod 2749)^((2749-1)/229) ≠ 1 :=
      @power_ne_one 2749 6 ((2749-1)/229) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime229,h229,True.intro⟩

theorem prime2777 : Nat.Prime 2777 := by
  apply prime_of_checked 2777 3 [2,2,2,347] (by decide +kernel)
  · exact @power_one 2777 3 (2777-1) [false,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2777)^((2777-1)/2) ≠ 1 :=
      @power_ne_one 2777 3 ((2777-1)/2) [false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (3 : ZMod 2777)^((2777-1)/347) ≠ 1 :=
      @power_ne_one 2777 3 ((2777-1)/347) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime347,h347,True.intro⟩

theorem prime2801 : Nat.Prime 2801 := by
  apply prime_of_checked 2801 3 [2,2,2,2,5,5,7] (by decide +kernel)
  · exact @power_one 2801 3 (2801-1) [false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2801)^((2801-1)/2) ≠ 1 :=
      @power_ne_one 2801 3 ((2801-1)/2) [false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2801)^((2801-1)/5) ≠ 1 :=
      @power_ne_one 2801 3 ((2801-1)/5) [false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2801)^((2801-1)/7) ≠ 1 :=
      @power_ne_one 2801 3 ((2801-1)/7) [false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,True.intro⟩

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

theorem prime2953 : Nat.Prime 2953 := by
  apply prime_of_checked 2953 13 [2,2,2,3,3,41] (by decide +kernel)
  · exact @power_one 2953 13 (2953-1) [false,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 2953)^((2953-1)/2) ≠ 1 :=
      @power_ne_one 2953 13 ((2953-1)/2) [false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2953)^((2953-1)/3) ≠ 1 :=
      @power_ne_one 2953 13 ((2953-1)/3) [false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (13 : ZMod 2953)^((2953-1)/41) ≠ 1 :=
      @power_ne_one 2953 13 ((2953-1)/41) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime41,h41,True.intro⟩

theorem prime3257 : Nat.Prime 3257 := by
  apply prime_of_checked 3257 3 [2,2,2,11,37] (by decide +kernel)
  · exact @power_one 3257 3 (3257-1) [false,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3257)^((3257-1)/2) ≠ 1 :=
      @power_ne_one 3257 3 ((3257-1)/2) [false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 3257)^((3257-1)/11) ≠ 1 :=
      @power_ne_one 3257 3 ((3257-1)/11) [false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 3257)^((3257-1)/37) ≠ 1 :=
      @power_ne_one 3257 3 ((3257-1)/37) [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime37,h37,True.intro⟩

theorem prime3307 : Nat.Prime 3307 := by
  apply prime_of_checked 3307 2 [2,3,19,29] (by decide +kernel)
  · exact @power_one 3307 2 (3307-1) [false,true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3307)^((3307-1)/2) ≠ 1 :=
      @power_ne_one 3307 2 ((3307-1)/2) [true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3307)^((3307-1)/3) ≠ 1 :=
      @power_ne_one 3307 2 ((3307-1)/3) [false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 3307)^((3307-1)/19) ≠ 1 :=
      @power_ne_one 3307 2 ((3307-1)/19) [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 3307)^((3307-1)/29) ≠ 1 :=
      @power_ne_one 3307 2 ((3307-1)/29) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime19,h19,prime29,h29,True.intro⟩

theorem prime3343 : Nat.Prime 3343 := by
  apply prime_of_checked 3343 5 [2,3,557] (by decide +kernel)
  · exact @power_one 3343 5 (3343-1) [false,true,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3343)^((3343-1)/2) ≠ 1 :=
      @power_ne_one 3343 5 ((3343-1)/2) [true,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3343)^((3343-1)/3) ≠ 1 :=
      @power_ne_one 3343 5 ((3343-1)/3) [false,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (5 : ZMod 3343)^((3343-1)/557) ≠ 1 :=
      @power_ne_one 3343 5 ((3343-1)/557) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime557,h557,True.intro⟩

theorem prime3371 : Nat.Prime 3371 := by
  apply prime_of_checked 3371 2 [2,5,337] (by decide +kernel)
  · exact @power_one 3371 2 (3371-1) [false,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3371)^((3371-1)/2) ≠ 1 :=
      @power_ne_one 3371 2 ((3371-1)/2) [true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3371)^((3371-1)/5) ≠ 1 :=
      @power_ne_one 3371 2 ((3371-1)/5) [false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (2 : ZMod 3371)^((3371-1)/337) ≠ 1 :=
      @power_ne_one 3371 2 ((3371-1)/337) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime337,h337,True.intro⟩

theorem prime3547 : Nat.Prime 3547 := by
  apply prime_of_checked 3547 2 [2,3,3,197] (by decide +kernel)
  · exact @power_one 3547 2 (3547-1) [false,true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3547)^((3547-1)/2) ≠ 1 :=
      @power_ne_one 3547 2 ((3547-1)/2) [true,false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3547)^((3547-1)/3) ≠ 1 :=
      @power_ne_one 3547 2 ((3547-1)/3) [false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (2 : ZMod 3547)^((3547-1)/197) ≠ 1 :=
      @power_ne_one 3547 2 ((3547-1)/197) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime197,h197,True.intro⟩

theorem prime3617 : Nat.Prime 3617 := by
  apply prime_of_checked 3617 3 [2,2,2,2,2,113] (by decide +kernel)
  · exact @power_one 3617 3 (3617-1) [false,false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3617)^((3617-1)/2) ≠ 1 :=
      @power_ne_one 3617 3 ((3617-1)/2) [false,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (3 : ZMod 3617)^((3617-1)/113) ≠ 1 :=
      @power_ne_one 3617 3 ((3617-1)/113) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime113,h113,True.intro⟩

theorem prime3733 : Nat.Prime 3733 := by
  apply prime_of_checked 3733 2 [2,2,3,311] (by decide +kernel)
  · exact @power_one 3733 2 (3733-1) [false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3733)^((3733-1)/2) ≠ 1 :=
      @power_ne_one 3733 2 ((3733-1)/2) [false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3733)^((3733-1)/3) ≠ 1 :=
      @power_ne_one 3733 2 ((3733-1)/3) [false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 3733)^((3733-1)/311) ≠ 1 :=
      @power_ne_one 3733 2 ((3733-1)/311) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime311,h311,True.intro⟩

theorem prime4013 : Nat.Prime 4013 := by
  apply prime_of_checked 4013 2 [2,2,17,59] (by decide +kernel)
  · exact @power_one 4013 2 (4013-1) [false,false,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 4013)^((4013-1)/2) ≠ 1 :=
      @power_ne_one 4013 2 ((4013-1)/2) [false,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 4013)^((4013-1)/17) ≠ 1 :=
      @power_ne_one 4013 2 ((4013-1)/17) [false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 4013)^((4013-1)/59) ≠ 1 :=
      @power_ne_one 4013 2 ((4013-1)/59) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime17,h17,prime59,h59,True.intro⟩

theorem prime4271 : Nat.Prime 4271 := by
  apply prime_of_checked 4271 7 [2,5,7,61] (by decide +kernel)
  · exact @power_one 4271 7 (4271-1) [false,true,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4271)^((4271-1)/2) ≠ 1 :=
      @power_ne_one 4271 7 ((4271-1)/2) [true,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 4271)^((4271-1)/5) ≠ 1 :=
      @power_ne_one 4271 7 ((4271-1)/5) [false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 4271)^((4271-1)/7) ≠ 1 :=
      @power_ne_one 4271 7 ((4271-1)/7) [false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (7 : ZMod 4271)^((4271-1)/61) ≠ 1 :=
      @power_ne_one 4271 7 ((4271-1)/61) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime61,h61,True.intro⟩

theorem prime4447 : Nat.Prime 4447 := by
  apply prime_of_checked 4447 3 [2,3,3,13,19] (by decide +kernel)
  · exact @power_one 4447 3 (4447-1) [false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4447)^((4447-1)/2) ≠ 1 :=
      @power_ne_one 4447 3 ((4447-1)/2) [true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4447)^((4447-1)/3) ≠ 1 :=
      @power_ne_one 4447 3 ((4447-1)/3) [false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 4447)^((4447-1)/13) ≠ 1 :=
      @power_ne_one 4447 3 ((4447-1)/13) [false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 4447)^((4447-1)/19) ≠ 1 :=
      @power_ne_one 4447 3 ((4447-1)/19) [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime19,h19,True.intro⟩

theorem prime4567 : Nat.Prime 4567 := by
  apply prime_of_checked 4567 3 [2,3,761] (by decide +kernel)
  · exact @power_one 4567 3 (4567-1) [false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4567)^((4567-1)/2) ≠ 1 :=
      @power_ne_one 4567 3 ((4567-1)/2) [true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4567)^((4567-1)/3) ≠ 1 :=
      @power_ne_one 4567 3 ((4567-1)/3) [false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (3 : ZMod 4567)^((4567-1)/761) ≠ 1 :=
      @power_ne_one 4567 3 ((4567-1)/761) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime761,h761,True.intro⟩

theorem prime4673 : Nat.Prime 4673 := by
  apply prime_of_checked 4673 3 [2,2,2,2,2,2,73] (by decide +kernel)
  · exact @power_one 4673 3 (4673-1) [false,false,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4673)^((4673-1)/2) ≠ 1 :=
      @power_ne_one 4673 3 ((4673-1)/2) [false,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (3 : ZMod 4673)^((4673-1)/73) ≠ 1 :=
      @power_ne_one 4673 3 ((4673-1)/73) [false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime73,h73,True.intro⟩

theorem prime4999 : Nat.Prime 4999 := by
  apply prime_of_checked 4999 3 [2,3,7,7,17] (by decide +kernel)
  · exact @power_one 4999 3 (4999-1) [false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4999)^((4999-1)/2) ≠ 1 :=
      @power_ne_one 4999 3 ((4999-1)/2) [true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4999)^((4999-1)/3) ≠ 1 :=
      @power_ne_one 4999 3 ((4999-1)/3) [false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 4999)^((4999-1)/7) ≠ 1 :=
      @power_ne_one 4999 3 ((4999-1)/7) [false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 4999)^((4999-1)/17) ≠ 1 :=
      @power_ne_one 4999 3 ((4999-1)/17) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime17,h17,True.intro⟩

end A154258.ThreePrime621241
