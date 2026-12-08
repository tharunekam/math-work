import Mathlib
import ThreePrime91079C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

theorem prime1619 : Nat.Prime 1619 := by
  apply prime_of_checked 1619 2 [2,809] (by decide +kernel)
  · exact @power_one 1619 2 (1619-1) [false,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1619)^((1619-1)/2) ≠ 1 :=
      @power_ne_one 1619 2 ((1619-1)/2) [true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h809 : (2 : ZMod 1619)^((1619-1)/809) ≠ 1 :=
      @power_ne_one 1619 2 ((1619-1)/809) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime809,h809,True.intro⟩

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

theorem prime1801 : Nat.Prime 1801 := by
  apply prime_of_checked 1801 11 [2,2,2,3,3,5,5] (by decide +kernel)
  · exact @power_one 1801 11 (1801-1) [false,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1801)^((1801-1)/2) ≠ 1 :=
      @power_ne_one 1801 11 ((1801-1)/2) [false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1801)^((1801-1)/3) ≠ 1 :=
      @power_ne_one 1801 11 ((1801-1)/3) [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1801)^((1801-1)/5) ≠ 1 :=
      @power_ne_one 1801 11 ((1801-1)/5) [false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,True.intro⟩

theorem prime1823 : Nat.Prime 1823 := by
  apply prime_of_checked 1823 5 [2,911] (by decide +kernel)
  · exact @power_one 1823 5 (1823-1) [false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1823)^((1823-1)/2) ≠ 1 :=
      @power_ne_one 1823 5 ((1823-1)/2) [true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h911 : (5 : ZMod 1823)^((1823-1)/911) ≠ 1 :=
      @power_ne_one 1823 5 ((1823-1)/911) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime911,h911,True.intro⟩

theorem prime1831 : Nat.Prime 1831 := by
  apply prime_of_checked 1831 3 [2,3,5,61] (by decide +kernel)
  · exact @power_one 1831 3 (1831-1) [false,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1831)^((1831-1)/2) ≠ 1 :=
      @power_ne_one 1831 3 ((1831-1)/2) [true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1831)^((1831-1)/3) ≠ 1 :=
      @power_ne_one 1831 3 ((1831-1)/3) [false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1831)^((1831-1)/5) ≠ 1 :=
      @power_ne_one 1831 3 ((1831-1)/5) [false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 1831)^((1831-1)/61) ≠ 1 :=
      @power_ne_one 1831 3 ((1831-1)/61) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime61,h61,True.intro⟩

theorem prime1931 : Nat.Prime 1931 := by
  apply prime_of_checked 1931 2 [2,5,193] (by decide +kernel)
  · exact @power_one 1931 2 (1931-1) [false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1931)^((1931-1)/2) ≠ 1 :=
      @power_ne_one 1931 2 ((1931-1)/2) [true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1931)^((1931-1)/5) ≠ 1 :=
      @power_ne_one 1931 2 ((1931-1)/5) [false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (2 : ZMod 1931)^((1931-1)/193) ≠ 1 :=
      @power_ne_one 1931 2 ((1931-1)/193) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime193,h193,True.intro⟩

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

theorem prime2003 : Nat.Prime 2003 := by
  apply prime_of_checked 2003 5 [2,7,11,13] (by decide +kernel)
  · exact @power_one 2003 5 (2003-1) [false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2003)^((2003-1)/2) ≠ 1 :=
      @power_ne_one 2003 5 ((2003-1)/2) [true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2003)^((2003-1)/7) ≠ 1 :=
      @power_ne_one 2003 5 ((2003-1)/7) [false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2003)^((2003-1)/11) ≠ 1 :=
      @power_ne_one 2003 5 ((2003-1)/11) [false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 2003)^((2003-1)/13) ≠ 1 :=
      @power_ne_one 2003 5 ((2003-1)/13) [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime11,h11,prime13,h13,True.intro⟩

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

theorem prime2269 : Nat.Prime 2269 := by
  apply prime_of_checked 2269 2 [2,2,3,3,3,3,7] (by decide +kernel)
  · exact @power_one 2269 2 (2269-1) [false,false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2269)^((2269-1)/2) ≠ 1 :=
      @power_ne_one 2269 2 ((2269-1)/2) [false,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2269)^((2269-1)/3) ≠ 1 :=
      @power_ne_one 2269 2 ((2269-1)/3) [false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2269)^((2269-1)/7) ≠ 1 :=
      @power_ne_one 2269 2 ((2269-1)/7) [false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime7,h7,True.intro⟩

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

theorem prime2437 : Nat.Prime 2437 := by
  apply prime_of_checked 2437 2 [2,2,3,7,29] (by decide +kernel)
  · exact @power_one 2437 2 (2437-1) [false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2437)^((2437-1)/2) ≠ 1 :=
      @power_ne_one 2437 2 ((2437-1)/2) [false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2437)^((2437-1)/3) ≠ 1 :=
      @power_ne_one 2437 2 ((2437-1)/3) [false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2437)^((2437-1)/7) ≠ 1 :=
      @power_ne_one 2437 2 ((2437-1)/7) [false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 2437)^((2437-1)/29) ≠ 1 :=
      @power_ne_one 2437 2 ((2437-1)/29) [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime29,h29,True.intro⟩

theorem prime2477 : Nat.Prime 2477 := by
  apply prime_of_checked 2477 2 [2,2,619] (by decide +kernel)
  · exact @power_one 2477 2 (2477-1) [false,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2477)^((2477-1)/2) ≠ 1 :=
      @power_ne_one 2477 2 ((2477-1)/2) [false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h619 : (2 : ZMod 2477)^((2477-1)/619) ≠ 1 :=
      @power_ne_one 2477 2 ((2477-1)/619) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime619,h619,True.intro⟩

theorem prime2617 : Nat.Prime 2617 := by
  apply prime_of_checked 2617 5 [2,2,2,3,109] (by decide +kernel)
  · exact @power_one 2617 5 (2617-1) [false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2617)^((2617-1)/2) ≠ 1 :=
      @power_ne_one 2617 5 ((2617-1)/2) [false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2617)^((2617-1)/3) ≠ 1 :=
      @power_ne_one 2617 5 ((2617-1)/3) [false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (5 : ZMod 2617)^((2617-1)/109) ≠ 1 :=
      @power_ne_one 2617 5 ((2617-1)/109) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime109,h109,True.intro⟩

theorem prime2657 : Nat.Prime 2657 := by
  apply prime_of_checked 2657 3 [2,2,2,2,2,83] (by decide +kernel)
  · exact @power_one 2657 3 (2657-1) [false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2657)^((2657-1)/2) ≠ 1 :=
      @power_ne_one 2657 3 ((2657-1)/2) [false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 2657)^((2657-1)/83) ≠ 1 :=
      @power_ne_one 2657 3 ((2657-1)/83) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime83,h83,True.intro⟩

theorem prime2689 : Nat.Prime 2689 := by
  apply prime_of_checked 2689 19 [2,2,2,2,2,2,2,3,7] (by decide +kernel)
  · exact @power_one 2689 19 (2689-1) [false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 2689)^((2689-1)/2) ≠ 1 :=
      @power_ne_one 2689 19 ((2689-1)/2) [false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 2689)^((2689-1)/3) ≠ 1 :=
      @power_ne_one 2689 19 ((2689-1)/3) [false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (19 : ZMod 2689)^((2689-1)/7) ≠ 1 :=
      @power_ne_one 2689 19 ((2689-1)/7) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,True.intro⟩

theorem prime2711 : Nat.Prime 2711 := by
  apply prime_of_checked 2711 7 [2,5,271] (by decide +kernel)
  · exact @power_one 2711 7 (2711-1) [false,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2711)^((2711-1)/2) ≠ 1 :=
      @power_ne_one 2711 7 ((2711-1)/2) [true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2711)^((2711-1)/5) ≠ 1 :=
      @power_ne_one 2711 7 ((2711-1)/5) [false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (7 : ZMod 2711)^((2711-1)/271) ≠ 1 :=
      @power_ne_one 2711 7 ((2711-1)/271) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime271,h271,True.intro⟩

theorem prime2833 : Nat.Prime 2833 := by
  apply prime_of_checked 2833 5 [2,2,2,2,3,59] (by decide +kernel)
  · exact @power_one 2833 5 (2833-1) [false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2833)^((2833-1)/2) ≠ 1 :=
      @power_ne_one 2833 5 ((2833-1)/2) [false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2833)^((2833-1)/3) ≠ 1 :=
      @power_ne_one 2833 5 ((2833-1)/3) [false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (5 : ZMod 2833)^((2833-1)/59) ≠ 1 :=
      @power_ne_one 2833 5 ((2833-1)/59) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime59,h59,True.intro⟩

theorem prime2887 : Nat.Prime 2887 := by
  apply prime_of_checked 2887 5 [2,3,13,37] (by decide +kernel)
  · exact @power_one 2887 5 (2887-1) [false,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2887)^((2887-1)/2) ≠ 1 :=
      @power_ne_one 2887 5 ((2887-1)/2) [true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2887)^((2887-1)/3) ≠ 1 :=
      @power_ne_one 2887 5 ((2887-1)/3) [false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 2887)^((2887-1)/13) ≠ 1 :=
      @power_ne_one 2887 5 ((2887-1)/13) [false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 2887)^((2887-1)/37) ≠ 1 :=
      @power_ne_one 2887 5 ((2887-1)/37) [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime37,h37,True.intro⟩

theorem prime2939 : Nat.Prime 2939 := by
  apply prime_of_checked 2939 2 [2,13,113] (by decide +kernel)
  · exact @power_one 2939 2 (2939-1) [false,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2939)^((2939-1)/2) ≠ 1 :=
      @power_ne_one 2939 2 ((2939-1)/2) [true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2939)^((2939-1)/13) ≠ 1 :=
      @power_ne_one 2939 2 ((2939-1)/13) [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 2939)^((2939-1)/113) ≠ 1 :=
      @power_ne_one 2939 2 ((2939-1)/113) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime113,h113,True.intro⟩

theorem prime3037 : Nat.Prime 3037 := by
  apply prime_of_checked 3037 2 [2,2,3,11,23] (by decide +kernel)
  · exact @power_one 3037 2 (3037-1) [false,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3037)^((3037-1)/2) ≠ 1 :=
      @power_ne_one 3037 2 ((3037-1)/2) [false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3037)^((3037-1)/3) ≠ 1 :=
      @power_ne_one 3037 2 ((3037-1)/3) [false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3037)^((3037-1)/11) ≠ 1 :=
      @power_ne_one 3037 2 ((3037-1)/11) [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 3037)^((3037-1)/23) ≠ 1 :=
      @power_ne_one 3037 2 ((3037-1)/23) [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime23,h23,True.intro⟩

theorem prime3187 : Nat.Prime 3187 := by
  apply prime_of_checked 3187 2 [2,3,3,3,59] (by decide +kernel)
  · exact @power_one 3187 2 (3187-1) [false,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3187)^((3187-1)/2) ≠ 1 :=
      @power_ne_one 3187 2 ((3187-1)/2) [true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3187)^((3187-1)/3) ≠ 1 :=
      @power_ne_one 3187 2 ((3187-1)/3) [false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 3187)^((3187-1)/59) ≠ 1 :=
      @power_ne_one 3187 2 ((3187-1)/59) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime59,h59,True.intro⟩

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

theorem prime3449 : Nat.Prime 3449 := by
  apply prime_of_checked 3449 3 [2,2,2,431] (by decide +kernel)
  · exact @power_one 3449 3 (3449-1) [false,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3449)^((3449-1)/2) ≠ 1 :=
      @power_ne_one 3449 3 ((3449-1)/2) [false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (3 : ZMod 3449)^((3449-1)/431) ≠ 1 :=
      @power_ne_one 3449 3 ((3449-1)/431) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime431,h431,True.intro⟩

theorem prime3457 : Nat.Prime 3457 := by
  apply prime_of_checked 3457 7 [2,2,2,2,2,2,2,3,3,3] (by decide +kernel)
  · exact @power_one 3457 7 (3457-1) [false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 3457)^((3457-1)/2) ≠ 1 :=
      @power_ne_one 3457 7 ((3457-1)/2) [false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3457)^((3457-1)/3) ≠ 1 :=
      @power_ne_one 3457 7 ((3457-1)/3) [false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

theorem prime3539 : Nat.Prime 3539 := by
  apply prime_of_checked 3539 2 [2,29,61] (by decide +kernel)
  · exact @power_one 3539 2 (3539-1) [false,true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3539)^((3539-1)/2) ≠ 1 :=
      @power_ne_one 3539 2 ((3539-1)/2) [true,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 3539)^((3539-1)/29) ≠ 1 :=
      @power_ne_one 3539 2 ((3539-1)/29) [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 3539)^((3539-1)/61) ≠ 1 :=
      @power_ne_one 3539 2 ((3539-1)/61) [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime29,h29,prime61,h61,True.intro⟩

theorem prime3583 : Nat.Prime 3583 := by
  apply prime_of_checked 3583 3 [2,3,3,199] (by decide +kernel)
  · exact @power_one 3583 3 (3583-1) [false,true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3583)^((3583-1)/2) ≠ 1 :=
      @power_ne_one 3583 3 ((3583-1)/2) [true,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3583)^((3583-1)/3) ≠ 1 :=
      @power_ne_one 3583 3 ((3583-1)/3) [false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (3 : ZMod 3583)^((3583-1)/199) ≠ 1 :=
      @power_ne_one 3583 3 ((3583-1)/199) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime199,h199,True.intro⟩

theorem prime3761 : Nat.Prime 3761 := by
  apply prime_of_checked 3761 3 [2,2,2,2,5,47] (by decide +kernel)
  · exact @power_one 3761 3 (3761-1) [false,false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3761)^((3761-1)/2) ≠ 1 :=
      @power_ne_one 3761 3 ((3761-1)/2) [false,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3761)^((3761-1)/5) ≠ 1 :=
      @power_ne_one 3761 3 ((3761-1)/5) [false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 3761)^((3761-1)/47) ≠ 1 :=
      @power_ne_one 3761 3 ((3761-1)/47) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime47,h47,True.intro⟩

theorem prime3847 : Nat.Prime 3847 := by
  apply prime_of_checked 3847 5 [2,3,641] (by decide +kernel)
  · exact @power_one 3847 5 (3847-1) [false,true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 3847)^((3847-1)/2) ≠ 1 :=
      @power_ne_one 3847 5 ((3847-1)/2) [true,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 3847)^((3847-1)/3) ≠ 1 :=
      @power_ne_one 3847 5 ((3847-1)/3) [false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h641 : (5 : ZMod 3847)^((3847-1)/641) ≠ 1 :=
      @power_ne_one 3847 5 ((3847-1)/641) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime641,h641,True.intro⟩

theorem prime3989 : Nat.Prime 3989 := by
  apply prime_of_checked 3989 2 [2,2,997] (by decide +kernel)
  · exact @power_one 3989 2 (3989-1) [false,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3989)^((3989-1)/2) ≠ 1 :=
      @power_ne_one 3989 2 ((3989-1)/2) [false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h997 : (2 : ZMod 3989)^((3989-1)/997) ≠ 1 :=
      @power_ne_one 3989 2 ((3989-1)/997) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime997,h997,True.intro⟩

theorem prime4007 : Nat.Prime 4007 := by
  apply prime_of_checked 4007 5 [2,2003] (by decide +kernel)
  · exact @power_one 4007 5 (4007-1) [false,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4007)^((4007-1)/2) ≠ 1 :=
      @power_ne_one 4007 5 ((4007-1)/2) [true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2003 : (5 : ZMod 4007)^((4007-1)/2003) ≠ 1 :=
      @power_ne_one 4007 5 ((4007-1)/2003) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2003,h2003,True.intro⟩

theorem prime4177 : Nat.Prime 4177 := by
  apply prime_of_checked 4177 5 [2,2,2,2,3,3,29] (by decide +kernel)
  · exact @power_one 4177 5 (4177-1) [false,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4177)^((4177-1)/2) ≠ 1 :=
      @power_ne_one 4177 5 ((4177-1)/2) [false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 4177)^((4177-1)/3) ≠ 1 :=
      @power_ne_one 4177 5 ((4177-1)/3) [false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 4177)^((4177-1)/29) ≠ 1 :=
      @power_ne_one 4177 5 ((4177-1)/29) [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

theorem prime4649 : Nat.Prime 4649 := by
  apply prime_of_checked 4649 3 [2,2,2,7,83] (by decide +kernel)
  · exact @power_one 4649 3 (4649-1) [false,false,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4649)^((4649-1)/2) ≠ 1 :=
      @power_ne_one 4649 3 ((4649-1)/2) [false,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 4649)^((4649-1)/7) ≠ 1 :=
      @power_ne_one 4649 3 ((4649-1)/7) [false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 4649)^((4649-1)/83) ≠ 1 :=
      @power_ne_one 4649 3 ((4649-1)/83) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime83,h83,True.intro⟩

theorem prime5021 : Nat.Prime 5021 := by
  apply prime_of_checked 5021 3 [2,2,5,251] (by decide +kernel)
  · exact @power_one 5021 3 (5021-1) [false,false,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5021)^((5021-1)/2) ≠ 1 :=
      @power_ne_one 5021 3 ((5021-1)/2) [false,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 5021)^((5021-1)/5) ≠ 1 :=
      @power_ne_one 5021 3 ((5021-1)/5) [false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (3 : ZMod 5021)^((5021-1)/251) ≠ 1 :=
      @power_ne_one 5021 3 ((5021-1)/251) [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime251,h251,True.intro⟩

theorem prime5101 : Nat.Prime 5101 := by
  apply prime_of_checked 5101 6 [2,2,3,5,5,17] (by decide +kernel)
  · exact @power_one 5101 6 (5101-1) [false,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 5101)^((5101-1)/2) ≠ 1 :=
      @power_ne_one 5101 6 ((5101-1)/2) [false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 5101)^((5101-1)/3) ≠ 1 :=
      @power_ne_one 5101 6 ((5101-1)/3) [false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 5101)^((5101-1)/5) ≠ 1 :=
      @power_ne_one 5101 6 ((5101-1)/5) [false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 5101)^((5101-1)/17) ≠ 1 :=
      @power_ne_one 5101 6 ((5101-1)/17) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime17,h17,True.intro⟩

theorem prime5171 : Nat.Prime 5171 := by
  apply prime_of_checked 5171 2 [2,5,11,47] (by decide +kernel)
  · exact @power_one 5171 2 (5171-1) [false,true,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5171)^((5171-1)/2) ≠ 1 :=
      @power_ne_one 5171 2 ((5171-1)/2) [true,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5171)^((5171-1)/5) ≠ 1 :=
      @power_ne_one 5171 2 ((5171-1)/5) [false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 5171)^((5171-1)/11) ≠ 1 :=
      @power_ne_one 5171 2 ((5171-1)/11) [false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 5171)^((5171-1)/47) ≠ 1 :=
      @power_ne_one 5171 2 ((5171-1)/47) [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime47,h47,True.intro⟩

theorem prime5347 : Nat.Prime 5347 := by
  apply prime_of_checked 5347 3 [2,3,3,3,3,3,11] (by decide +kernel)
  · exact @power_one 5347 3 (5347-1) [false,true,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 5347)^((5347-1)/2) ≠ 1 :=
      @power_ne_one 5347 3 ((5347-1)/2) [true,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5347)^((5347-1)/3) ≠ 1 :=
      @power_ne_one 5347 3 ((5347-1)/3) [false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 5347)^((5347-1)/11) ≠ 1 :=
      @power_ne_one 5347 3 ((5347-1)/11) [false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

theorem prime5557 : Nat.Prime 5557 := by
  apply prime_of_checked 5557 2 [2,2,3,463] (by decide +kernel)
  · exact @power_one 5557 2 (5557-1) [false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5557)^((5557-1)/2) ≠ 1 :=
      @power_ne_one 5557 2 ((5557-1)/2) [false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5557)^((5557-1)/3) ≠ 1 :=
      @power_ne_one 5557 2 ((5557-1)/3) [false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h463 : (2 : ZMod 5557)^((5557-1)/463) ≠ 1 :=
      @power_ne_one 5557 2 ((5557-1)/463) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime463,h463,True.intro⟩

end A154258.ThreePrime91079
