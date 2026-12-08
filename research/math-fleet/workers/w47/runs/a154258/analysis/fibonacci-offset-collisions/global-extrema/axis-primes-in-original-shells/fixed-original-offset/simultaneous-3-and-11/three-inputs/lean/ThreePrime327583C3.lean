import Mathlib
import ThreePrime327583C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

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

theorem prime1487 : Nat.Prime 1487 := by
  apply prime_of_checked 1487 5 [2,743] (by decide +kernel)
  · exact @power_one 1487 5 (1487-1) [false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1487)^((1487-1)/2) ≠ 1 :=
      @power_ne_one 1487 5 ((1487-1)/2) [true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h743 : (5 : ZMod 1487)^((1487-1)/743) ≠ 1 :=
      @power_ne_one 1487 5 ((1487-1)/743) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime743,h743,True.intro⟩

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

theorem prime1609 : Nat.Prime 1609 := by
  apply prime_of_checked 1609 7 [2,2,2,3,67] (by decide +kernel)
  · exact @power_one 1609 7 (1609-1) [false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1609)^((1609-1)/2) ≠ 1 :=
      @power_ne_one 1609 7 ((1609-1)/2) [false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1609)^((1609-1)/3) ≠ 1 :=
      @power_ne_one 1609 7 ((1609-1)/3) [false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (7 : ZMod 1609)^((1609-1)/67) ≠ 1 :=
      @power_ne_one 1609 7 ((1609-1)/67) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime67,h67,True.intro⟩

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

theorem prime1697 : Nat.Prime 1697 := by
  apply prime_of_checked 1697 3 [2,2,2,2,2,53] (by decide +kernel)
  · exact @power_one 1697 3 (1697-1) [false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1697)^((1697-1)/2) ≠ 1 :=
      @power_ne_one 1697 3 ((1697-1)/2) [false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 1697)^((1697-1)/53) ≠ 1 :=
      @power_ne_one 1697 3 ((1697-1)/53) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime53,h53,True.intro⟩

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

theorem prime1787 : Nat.Prime 1787 := by
  apply prime_of_checked 1787 2 [2,19,47] (by decide +kernel)
  · exact @power_one 1787 2 (1787-1) [false,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1787)^((1787-1)/2) ≠ 1 :=
      @power_ne_one 1787 2 ((1787-1)/2) [true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 1787)^((1787-1)/19) ≠ 1 :=
      @power_ne_one 1787 2 ((1787-1)/19) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 1787)^((1787-1)/47) ≠ 1 :=
      @power_ne_one 1787 2 ((1787-1)/47) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime47,h47,True.intro⟩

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

theorem prime1867 : Nat.Prime 1867 := by
  apply prime_of_checked 1867 2 [2,3,311] (by decide +kernel)
  · exact @power_one 1867 2 (1867-1) [false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1867)^((1867-1)/2) ≠ 1 :=
      @power_ne_one 1867 2 ((1867-1)/2) [true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1867)^((1867-1)/3) ≠ 1 :=
      @power_ne_one 1867 2 ((1867-1)/3) [false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h311 : (2 : ZMod 1867)^((1867-1)/311) ≠ 1 :=
      @power_ne_one 1867 2 ((1867-1)/311) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime311,h311,True.intro⟩

theorem prime1877 : Nat.Prime 1877 := by
  apply prime_of_checked 1877 2 [2,2,7,67] (by decide +kernel)
  · exact @power_one 1877 2 (1877-1) [false,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1877)^((1877-1)/2) ≠ 1 :=
      @power_ne_one 1877 2 ((1877-1)/2) [false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1877)^((1877-1)/7) ≠ 1 :=
      @power_ne_one 1877 2 ((1877-1)/7) [false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 1877)^((1877-1)/67) ≠ 1 :=
      @power_ne_one 1877 2 ((1877-1)/67) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime67,h67,True.intro⟩

theorem prime1889 : Nat.Prime 1889 := by
  apply prime_of_checked 1889 3 [2,2,2,2,2,59] (by decide +kernel)
  · exact @power_one 1889 3 (1889-1) [false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1889)^((1889-1)/2) ≠ 1 :=
      @power_ne_one 1889 3 ((1889-1)/2) [false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 1889)^((1889-1)/59) ≠ 1 :=
      @power_ne_one 1889 3 ((1889-1)/59) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime59,h59,True.intro⟩

theorem prime1913 : Nat.Prime 1913 := by
  apply prime_of_checked 1913 3 [2,2,2,239] (by decide +kernel)
  · exact @power_one 1913 3 (1913-1) [false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1913)^((1913-1)/2) ≠ 1 :=
      @power_ne_one 1913 3 ((1913-1)/2) [false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (3 : ZMod 1913)^((1913-1)/239) ≠ 1 :=
      @power_ne_one 1913 3 ((1913-1)/239) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime239,h239,True.intro⟩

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

theorem prime2027 : Nat.Prime 2027 := by
  apply prime_of_checked 2027 2 [2,1013] (by decide +kernel)
  · exact @power_one 2027 2 (2027-1) [false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2027)^((2027-1)/2) ≠ 1 :=
      @power_ne_one 2027 2 ((2027-1)/2) [true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1013 : (2 : ZMod 2027)^((2027-1)/1013) ≠ 1 :=
      @power_ne_one 2027 2 ((2027-1)/1013) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1013,h1013,True.intro⟩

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

theorem prime2083 : Nat.Prime 2083 := by
  apply prime_of_checked 2083 2 [2,3,347] (by decide +kernel)
  · exact @power_one 2083 2 (2083-1) [false,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2083)^((2083-1)/2) ≠ 1 :=
      @power_ne_one 2083 2 ((2083-1)/2) [true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2083)^((2083-1)/3) ≠ 1 :=
      @power_ne_one 2083 2 ((2083-1)/3) [false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (2 : ZMod 2083)^((2083-1)/347) ≠ 1 :=
      @power_ne_one 2083 2 ((2083-1)/347) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime347,h347,True.intro⟩

theorem prime2089 : Nat.Prime 2089 := by
  apply prime_of_checked 2089 7 [2,2,2,3,3,29] (by decide +kernel)
  · exact @power_one 2089 7 (2089-1) [false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2089)^((2089-1)/2) ≠ 1 :=
      @power_ne_one 2089 7 ((2089-1)/2) [false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2089)^((2089-1)/3) ≠ 1 :=
      @power_ne_one 2089 7 ((2089-1)/3) [false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 2089)^((2089-1)/29) ≠ 1 :=
      @power_ne_one 2089 7 ((2089-1)/29) [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

theorem prime2113 : Nat.Prime 2113 := by
  apply prime_of_checked 2113 5 [2,2,2,2,2,2,3,11] (by decide +kernel)
  · exact @power_one 2113 5 (2113-1) [false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2113)^((2113-1)/2) ≠ 1 :=
      @power_ne_one 2113 5 ((2113-1)/2) [false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2113)^((2113-1)/3) ≠ 1 :=
      @power_ne_one 2113 5 ((2113-1)/3) [false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2113)^((2113-1)/11) ≠ 1 :=
      @power_ne_one 2113 5 ((2113-1)/11) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime11,h11,True.intro⟩

theorem prime2243 : Nat.Prime 2243 := by
  apply prime_of_checked 2243 2 [2,19,59] (by decide +kernel)
  · exact @power_one 2243 2 (2243-1) [false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2243)^((2243-1)/2) ≠ 1 :=
      @power_ne_one 2243 2 ((2243-1)/2) [true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2243)^((2243-1)/19) ≠ 1 :=
      @power_ne_one 2243 2 ((2243-1)/19) [false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2243)^((2243-1)/59) ≠ 1 :=
      @power_ne_one 2243 2 ((2243-1)/59) [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime59,h59,True.intro⟩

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

theorem prime2351 : Nat.Prime 2351 := by
  apply prime_of_checked 2351 13 [2,5,5,47] (by decide +kernel)
  · exact @power_one 2351 13 (2351-1) [false,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 2351)^((2351-1)/2) ≠ 1 :=
      @power_ne_one 2351 13 ((2351-1)/2) [true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 2351)^((2351-1)/5) ≠ 1 :=
      @power_ne_one 2351 13 ((2351-1)/5) [false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (13 : ZMod 2351)^((2351-1)/47) ≠ 1 :=
      @power_ne_one 2351 13 ((2351-1)/47) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime47,h47,True.intro⟩

theorem prime2357 : Nat.Prime 2357 := by
  apply prime_of_checked 2357 2 [2,2,19,31] (by decide +kernel)
  · exact @power_one 2357 2 (2357-1) [false,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2357)^((2357-1)/2) ≠ 1 :=
      @power_ne_one 2357 2 ((2357-1)/2) [false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2357)^((2357-1)/19) ≠ 1 :=
      @power_ne_one 2357 2 ((2357-1)/19) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2357)^((2357-1)/31) ≠ 1 :=
      @power_ne_one 2357 2 ((2357-1)/31) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime31,h31,True.intro⟩

theorem prime2467 : Nat.Prime 2467 := by
  apply prime_of_checked 2467 2 [2,3,3,137] (by decide +kernel)
  · exact @power_one 2467 2 (2467-1) [false,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2467)^((2467-1)/2) ≠ 1 :=
      @power_ne_one 2467 2 ((2467-1)/2) [true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2467)^((2467-1)/3) ≠ 1 :=
      @power_ne_one 2467 2 ((2467-1)/3) [false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h137 : (2 : ZMod 2467)^((2467-1)/137) ≠ 1 :=
      @power_ne_one 2467 2 ((2467-1)/137) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime137,h137,True.intro⟩

theorem prime2477 : Nat.Prime 2477 := by
  apply prime_of_checked 2477 2 [2,2,619] (by decide +kernel)
  · exact @power_one 2477 2 (2477-1) [false,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2477)^((2477-1)/2) ≠ 1 :=
      @power_ne_one 2477 2 ((2477-1)/2) [false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h619 : (2 : ZMod 2477)^((2477-1)/619) ≠ 1 :=
      @power_ne_one 2477 2 ((2477-1)/619) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime619,h619,True.intro⟩

theorem prime2543 : Nat.Prime 2543 := by
  apply prime_of_checked 2543 5 [2,31,41] (by decide +kernel)
  · exact @power_one 2543 5 (2543-1) [false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2543)^((2543-1)/2) ≠ 1 :=
      @power_ne_one 2543 5 ((2543-1)/2) [true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 2543)^((2543-1)/31) ≠ 1 :=
      @power_ne_one 2543 5 ((2543-1)/31) [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 2543)^((2543-1)/41) ≠ 1 :=
      @power_ne_one 2543 5 ((2543-1)/41) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime41,h41,True.intro⟩

theorem prime2671 : Nat.Prime 2671 := by
  apply prime_of_checked 2671 7 [2,3,5,89] (by decide +kernel)
  · exact @power_one 2671 7 (2671-1) [false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2671)^((2671-1)/2) ≠ 1 :=
      @power_ne_one 2671 7 ((2671-1)/2) [true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2671)^((2671-1)/3) ≠ 1 :=
      @power_ne_one 2671 7 ((2671-1)/3) [false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2671)^((2671-1)/5) ≠ 1 :=
      @power_ne_one 2671 7 ((2671-1)/5) [false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (7 : ZMod 2671)^((2671-1)/89) ≠ 1 :=
      @power_ne_one 2671 7 ((2671-1)/89) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime89,h89,True.intro⟩

theorem prime2713 : Nat.Prime 2713 := by
  apply prime_of_checked 2713 5 [2,2,2,3,113] (by decide +kernel)
  · exact @power_one 2713 5 (2713-1) [false,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2713)^((2713-1)/2) ≠ 1 :=
      @power_ne_one 2713 5 ((2713-1)/2) [false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2713)^((2713-1)/3) ≠ 1 :=
      @power_ne_one 2713 5 ((2713-1)/3) [false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (5 : ZMod 2713)^((2713-1)/113) ≠ 1 :=
      @power_ne_one 2713 5 ((2713-1)/113) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime113,h113,True.intro⟩

theorem prime2857 : Nat.Prime 2857 := by
  apply prime_of_checked 2857 11 [2,2,2,3,7,17] (by decide +kernel)
  · exact @power_one 2857 11 (2857-1) [false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 2857)^((2857-1)/2) ≠ 1 :=
      @power_ne_one 2857 11 ((2857-1)/2) [false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2857)^((2857-1)/3) ≠ 1 :=
      @power_ne_one 2857 11 ((2857-1)/3) [false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 2857)^((2857-1)/7) ≠ 1 :=
      @power_ne_one 2857 11 ((2857-1)/7) [false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (11 : ZMod 2857)^((2857-1)/17) ≠ 1 :=
      @power_ne_one 2857 11 ((2857-1)/17) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime17,h17,True.intro⟩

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

theorem prime3109 : Nat.Prime 3109 := by
  apply prime_of_checked 3109 6 [2,2,3,7,37] (by decide +kernel)
  · exact @power_one 3109 6 (3109-1) [false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 3109)^((3109-1)/2) ≠ 1 :=
      @power_ne_one 3109 6 ((3109-1)/2) [false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3109)^((3109-1)/3) ≠ 1 :=
      @power_ne_one 3109 6 ((3109-1)/3) [false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 3109)^((3109-1)/7) ≠ 1 :=
      @power_ne_one 3109 6 ((3109-1)/7) [false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (6 : ZMod 3109)^((3109-1)/37) ≠ 1 :=
      @power_ne_one 3109 6 ((3109-1)/37) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime37,h37,True.intro⟩

theorem prime3259 : Nat.Prime 3259 := by
  apply prime_of_checked 3259 3 [2,3,3,181] (by decide +kernel)
  · exact @power_one 3259 3 (3259-1) [false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3259)^((3259-1)/2) ≠ 1 :=
      @power_ne_one 3259 3 ((3259-1)/2) [true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3259)^((3259-1)/3) ≠ 1 :=
      @power_ne_one 3259 3 ((3259-1)/3) [false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 3259)^((3259-1)/181) ≠ 1 :=
      @power_ne_one 3259 3 ((3259-1)/181) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime181,h181,True.intro⟩

theorem prime3271 : Nat.Prime 3271 := by
  apply prime_of_checked 3271 3 [2,3,5,109] (by decide +kernel)
  · exact @power_one 3271 3 (3271-1) [false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3271)^((3271-1)/2) ≠ 1 :=
      @power_ne_one 3271 3 ((3271-1)/2) [true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3271)^((3271-1)/3) ≠ 1 :=
      @power_ne_one 3271 3 ((3271-1)/3) [false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3271)^((3271-1)/5) ≠ 1 :=
      @power_ne_one 3271 3 ((3271-1)/5) [false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 3271)^((3271-1)/109) ≠ 1 :=
      @power_ne_one 3271 3 ((3271-1)/109) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime109,h109,True.intro⟩

theorem prime3359 : Nat.Prime 3359 := by
  apply prime_of_checked 3359 11 [2,23,73] (by decide +kernel)
  · exact @power_one 3359 11 (3359-1) [false,true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 3359)^((3359-1)/2) ≠ 1 :=
      @power_ne_one 3359 11 ((3359-1)/2) [true,true,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 3359)^((3359-1)/23) ≠ 1 :=
      @power_ne_one 3359 11 ((3359-1)/23) [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (11 : ZMod 3359)^((3359-1)/73) ≠ 1 :=
      @power_ne_one 3359 11 ((3359-1)/73) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime73,h73,True.intro⟩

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

theorem prime3413 : Nat.Prime 3413 := by
  apply prime_of_checked 3413 2 [2,2,853] (by decide +kernel)
  · exact @power_one 3413 2 (3413-1) [false,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3413)^((3413-1)/2) ≠ 1 :=
      @power_ne_one 3413 2 ((3413-1)/2) [false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h853 : (2 : ZMod 3413)^((3413-1)/853) ≠ 1 :=
      @power_ne_one 3413 2 ((3413-1)/853) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime853,h853,True.intro⟩

end A154258.ThreePrime327583
