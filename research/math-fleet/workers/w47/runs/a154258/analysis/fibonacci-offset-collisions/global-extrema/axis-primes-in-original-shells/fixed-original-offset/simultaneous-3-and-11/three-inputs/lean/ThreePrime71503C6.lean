import Mathlib
import ThreePrime71503C5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime71503
open A154258.KernelPratt

theorem prime120907 : Nat.Prime 120907 := by
  apply prime_of_checked 120907 2 [2,3,3,3,2239] (by decide +kernel)
  · exact @power_one 120907 2 (120907-1) [false,true,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 120907)^((120907-1)/2) ≠ 1 :=
      @power_ne_one 120907 2 ((120907-1)/2) [true,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 120907)^((120907-1)/3) ≠ 1 :=
      @power_ne_one 120907 2 ((120907-1)/3) [false,true,true,true,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2239 : (2 : ZMod 120907)^((120907-1)/2239) ≠ 1 :=
      @power_ne_one 120907 2 ((120907-1)/2239) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime2239,h2239,True.intro⟩

theorem prime135599 : Nat.Prime 135599 := by
  apply prime_of_checked 135599 7 [2,151,449] (by decide +kernel)
  · exact @power_one 135599 7 (135599-1) [false,true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 135599)^((135599-1)/2) ≠ 1 :=
      @power_ne_one 135599 7 ((135599-1)/2) [true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (7 : ZMod 135599)^((135599-1)/151) ≠ 1 :=
      @power_ne_one 135599 7 ((135599-1)/151) [false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h449 : (7 : ZMod 135599)^((135599-1)/449) ≠ 1 :=
      @power_ne_one 135599 7 ((135599-1)/449) [false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime151,h151,prime449,h449,True.intro⟩

theorem prime151357 : Nat.Prime 151357 := by
  apply prime_of_checked 151357 2 [2,2,3,12613] (by decide +kernel)
  · exact @power_one 151357 2 (151357-1) [false,false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 151357)^((151357-1)/2) ≠ 1 :=
      @power_ne_one 151357 2 ((151357-1)/2) [false,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 151357)^((151357-1)/3) ≠ 1 :=
      @power_ne_one 151357 2 ((151357-1)/3) [false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12613 : (2 : ZMod 151357)^((151357-1)/12613) ≠ 1 :=
      @power_ne_one 151357 2 ((151357-1)/12613) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime12613,h12613,True.intro⟩

theorem prime170363 : Nat.Prime 170363 := by
  apply prime_of_checked 170363 2 [2,103,827] (by decide +kernel)
  · exact @power_one 170363 2 (170363-1) [false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 170363)^((170363-1)/2) ≠ 1 :=
      @power_ne_one 170363 2 ((170363-1)/2) [true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 170363)^((170363-1)/103) ≠ 1 :=
      @power_ne_one 170363 2 ((170363-1)/103) [false,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h827 : (2 : ZMod 170363)^((170363-1)/827) ≠ 1 :=
      @power_ne_one 170363 2 ((170363-1)/827) [false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime103,h103,prime827,h827,True.intro⟩

theorem prime175211 : Nat.Prime 175211 := by
  apply prime_of_checked 175211 7 [2,5,7,2503] (by decide +kernel)
  · exact @power_one 175211 7 (175211-1) [false,true,false,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 175211)^((175211-1)/2) ≠ 1 :=
      @power_ne_one 175211 7 ((175211-1)/2) [true,false,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 175211)^((175211-1)/5) ≠ 1 :=
      @power_ne_one 175211 7 ((175211-1)/5) [false,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 175211)^((175211-1)/7) ≠ 1 :=
      @power_ne_one 175211 7 ((175211-1)/7) [false,true,true,false,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2503 : (7 : ZMod 175211)^((175211-1)/2503) ≠ 1 :=
      @power_ne_one 175211 7 ((175211-1)/2503) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime2503,h2503,True.intro⟩

theorem prime181031 : Nat.Prime 181031 := by
  apply prime_of_checked 181031 14 [2,5,43,421] (by decide +kernel)
  · exact @power_one 181031 14 (181031-1) [false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 181031)^((181031-1)/2) ≠ 1 :=
      @power_ne_one 181031 14 ((181031-1)/2) [true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 181031)^((181031-1)/5) ≠ 1 :=
      @power_ne_one 181031 14 ((181031-1)/5) [false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (14 : ZMod 181031)^((181031-1)/43) ≠ 1 :=
      @power_ne_one 181031 14 ((181031-1)/43) [false,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (14 : ZMod 181031)^((181031-1)/421) ≠ 1 :=
      @power_ne_one 181031 14 ((181031-1)/421) [false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime43,h43,prime421,h421,True.intro⟩

theorem prime184999 : Nat.Prime 184999 := by
  apply prime_of_checked 184999 11 [2,3,11,2803] (by decide +kernel)
  · exact @power_one 184999 11 (184999-1) [false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 184999)^((184999-1)/2) ≠ 1 :=
      @power_ne_one 184999 11 ((184999-1)/2) [true,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 184999)^((184999-1)/3) ≠ 1 :=
      @power_ne_one 184999 11 ((184999-1)/3) [false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 184999)^((184999-1)/11) ≠ 1 :=
      @power_ne_one 184999 11 ((184999-1)/11) [false,true,false,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2803 : (11 : ZMod 184999)^((184999-1)/2803) ≠ 1 :=
      @power_ne_one 184999 11 ((184999-1)/2803) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime2803,h2803,True.intro⟩

theorem prime194101 : Nat.Prime 194101 := by
  apply prime_of_checked 194101 2 [2,2,3,5,5,647] (by decide +kernel)
  · exact @power_one 194101 2 (194101-1) [false,false,true,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 194101)^((194101-1)/2) ≠ 1 :=
      @power_ne_one 194101 2 ((194101-1)/2) [false,true,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 194101)^((194101-1)/3) ≠ 1 :=
      @power_ne_one 194101 2 ((194101-1)/3) [false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 194101)^((194101-1)/5) ≠ 1 :=
      @power_ne_one 194101 2 ((194101-1)/5) [false,false,true,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h647 : (2 : ZMod 194101)^((194101-1)/647) ≠ 1 :=
      @power_ne_one 194101 2 ((194101-1)/647) [false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime647,h647,True.intro⟩

theorem prime207257 : Nat.Prime 207257 := by
  apply prime_of_checked 207257 3 [2,2,2,7,3701] (by decide +kernel)
  · exact @power_one 207257 3 (207257-1) [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 207257)^((207257-1)/2) ≠ 1 :=
      @power_ne_one 207257 3 ((207257-1)/2) [false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 207257)^((207257-1)/7) ≠ 1 :=
      @power_ne_one 207257 3 ((207257-1)/7) [false,false,false,true,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3701 : (3 : ZMod 207257)^((207257-1)/3701) ≠ 1 :=
      @power_ne_one 207257 3 ((207257-1)/3701) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime3701,h3701,True.intro⟩

theorem prime240259 : Nat.Prime 240259 := by
  apply prime_of_checked 240259 2 [2,3,23,1741] (by decide +kernel)
  · exact @power_one 240259 2 (240259-1) [false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 240259)^((240259-1)/2) ≠ 1 :=
      @power_ne_one 240259 2 ((240259-1)/2) [true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 240259)^((240259-1)/3) ≠ 1 :=
      @power_ne_one 240259 2 ((240259-1)/3) [false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 240259)^((240259-1)/23) ≠ 1 :=
      @power_ne_one 240259 2 ((240259-1)/23) [false,true,true,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1741 : (2 : ZMod 240259)^((240259-1)/1741) ≠ 1 :=
      @power_ne_one 240259 2 ((240259-1)/1741) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23,h23,prime1741,h1741,True.intro⟩

theorem prime268297 : Nat.Prime 268297 := by
  apply prime_of_checked 268297 5 [2,2,2,3,7,1597] (by decide +kernel)
  · exact @power_one 268297 5 (268297-1) [false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 268297)^((268297-1)/2) ≠ 1 :=
      @power_ne_one 268297 5 ((268297-1)/2) [false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 268297)^((268297-1)/3) ≠ 1 :=
      @power_ne_one 268297 5 ((268297-1)/3) [false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 268297)^((268297-1)/7) ≠ 1 :=
      @power_ne_one 268297 5 ((268297-1)/7) [false,false,false,true,true,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1597 : (5 : ZMod 268297)^((268297-1)/1597) ≠ 1 :=
      @power_ne_one 268297 5 ((268297-1)/1597) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime1597,h1597,True.intro⟩

theorem prime277051 : Nat.Prime 277051 := by
  apply prime_of_checked 277051 2 [2,3,5,5,1847] (by decide +kernel)
  · exact @power_one 277051 2 (277051-1) [false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 277051)^((277051-1)/2) ≠ 1 :=
      @power_ne_one 277051 2 ((277051-1)/2) [true,false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 277051)^((277051-1)/3) ≠ 1 :=
      @power_ne_one 277051 2 ((277051-1)/3) [false,true,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 277051)^((277051-1)/5) ≠ 1 :=
      @power_ne_one 277051 2 ((277051-1)/5) [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1847 : (2 : ZMod 277051)^((277051-1)/1847) ≠ 1 :=
      @power_ne_one 277051 2 ((277051-1)/1847) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime1847,h1847,True.intro⟩

theorem prime290621 : Nat.Prime 290621 := by
  apply prime_of_checked 290621 2 [2,2,5,11,1321] (by decide +kernel)
  · exact @power_one 290621 2 (290621-1) [false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 290621)^((290621-1)/2) ≠ 1 :=
      @power_ne_one 290621 2 ((290621-1)/2) [false,true,true,true,true,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 290621)^((290621-1)/5) ≠ 1 :=
      @power_ne_one 290621 2 ((290621-1)/5) [false,false,true,true,false,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 290621)^((290621-1)/11) ≠ 1 :=
      @power_ne_one 290621 2 ((290621-1)/11) [false,false,true,false,true,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1321 : (2 : ZMod 290621)^((290621-1)/1321) ≠ 1 :=
      @power_ne_one 290621 2 ((290621-1)/1321) [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime1321,h1321,True.intro⟩

theorem prime307399 : Nat.Prime 307399 := by
  apply prime_of_checked 307399 3 [2,3,7,13,563] (by decide +kernel)
  · exact @power_one 307399 3 (307399-1) [false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 307399)^((307399-1)/2) ≠ 1 :=
      @power_ne_one 307399 3 ((307399-1)/2) [true,true,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 307399)^((307399-1)/3) ≠ 1 :=
      @power_ne_one 307399 3 ((307399-1)/3) [false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 307399)^((307399-1)/7) ≠ 1 :=
      @power_ne_one 307399 3 ((307399-1)/7) [false,true,false,true,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 307399)^((307399-1)/13) ≠ 1 :=
      @power_ne_one 307399 3 ((307399-1)/13) [false,true,true,true,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (3 : ZMod 307399)^((307399-1)/563) ≠ 1 :=
      @power_ne_one 307399 3 ((307399-1)/563) [false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime13,h13,prime563,h563,True.intro⟩

theorem prime492781 : Nat.Prime 492781 := by
  apply prime_of_checked 492781 6 [2,2,3,5,43,191] (by decide +kernel)
  · exact @power_one 492781 6 (492781-1) [false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 492781)^((492781-1)/2) ≠ 1 :=
      @power_ne_one 492781 6 ((492781-1)/2) [false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 492781)^((492781-1)/3) ≠ 1 :=
      @power_ne_one 492781 6 ((492781-1)/3) [false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 492781)^((492781-1)/5) ≠ 1 :=
      @power_ne_one 492781 6 ((492781-1)/5) [false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 492781)^((492781-1)/43) ≠ 1 :=
      @power_ne_one 492781 6 ((492781-1)/43) [false,false,true,false,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (6 : ZMod 492781)^((492781-1)/191) ≠ 1 :=
      @power_ne_one 492781 6 ((492781-1)/191) [false,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime43,h43,prime191,h191,True.intro⟩

theorem prime503771 : Nat.Prime 503771 := by
  apply prime_of_checked 503771 2 [2,5,50377] (by decide +kernel)
  · exact @power_one 503771 2 (503771-1) [false,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 503771)^((503771-1)/2) ≠ 1 :=
      @power_ne_one 503771 2 ((503771-1)/2) [true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 503771)^((503771-1)/5) ≠ 1 :=
      @power_ne_one 503771 2 ((503771-1)/5) [false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h50377 : (2 : ZMod 503771)^((503771-1)/50377) ≠ 1 :=
      @power_ne_one 503771 2 ((503771-1)/50377) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime50377,h50377,True.intro⟩

theorem prime534601 : Nat.Prime 534601 := by
  apply prime_of_checked 534601 47 [2,2,2,3,3,3,3,3,5,5,11] (by decide +kernel)
  · exact @power_one 534601 47 (534601-1) [false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (47 : ZMod 534601)^((534601-1)/2) ≠ 1 :=
      @power_ne_one 534601 47 ((534601-1)/2) [false,false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (47 : ZMod 534601)^((534601-1)/3) ≠ 1 :=
      @power_ne_one 534601 47 ((534601-1)/3) [false,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (47 : ZMod 534601)^((534601-1)/5) ≠ 1 :=
      @power_ne_one 534601 47 ((534601-1)/5) [false,false,false,true,false,true,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (47 : ZMod 534601)^((534601-1)/11) ≠ 1 :=
      @power_ne_one 534601 47 ((534601-1)/11) [false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime11,h11,True.intro⟩

theorem prime578803 : Nat.Prime 578803 := by
  apply prime_of_checked 578803 3 [2,3,7,13781] (by decide +kernel)
  · exact @power_one 578803 3 (578803-1) [false,true,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 578803)^((578803-1)/2) ≠ 1 :=
      @power_ne_one 578803 3 ((578803-1)/2) [true,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 578803)^((578803-1)/3) ≠ 1 :=
      @power_ne_one 578803 3 ((578803-1)/3) [false,true,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 578803)^((578803-1)/7) ≠ 1 :=
      @power_ne_one 578803 3 ((578803-1)/7) [false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13781 : (3 : ZMod 578803)^((578803-1)/13781) ≠ 1 :=
      @power_ne_one 578803 3 ((578803-1)/13781) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime13781,h13781,True.intro⟩

theorem prime641513 : Nat.Prime 641513 := by
  apply prime_of_checked 641513 3 [2,2,2,17,53,89] (by decide +kernel)
  · exact @power_one 641513 3 (641513-1) [false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 641513)^((641513-1)/2) ≠ 1 :=
      @power_ne_one 641513 3 ((641513-1)/2) [false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 641513)^((641513-1)/17) ≠ 1 :=
      @power_ne_one 641513 3 ((641513-1)/17) [false,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 641513)^((641513-1)/53) ≠ 1 :=
      @power_ne_one 641513 3 ((641513-1)/53) [false,false,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 641513)^((641513-1)/89) ≠ 1 :=
      @power_ne_one 641513 3 ((641513-1)/89) [false,false,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime53,h53,prime89,h89,True.intro⟩

theorem prime671467 : Nat.Prime 671467 := by
  apply prime_of_checked 671467 2 [2,3,17,29,227] (by decide +kernel)
  · exact @power_one 671467 2 (671467-1) [false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 671467)^((671467-1)/2) ≠ 1 :=
      @power_ne_one 671467 2 ((671467-1)/2) [true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 671467)^((671467-1)/3) ≠ 1 :=
      @power_ne_one 671467 2 ((671467-1)/3) [false,true,true,true,false,false,true,false,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 671467)^((671467-1)/17) ≠ 1 :=
      @power_ne_one 671467 2 ((671467-1)/17) [false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 671467)^((671467-1)/29) ≠ 1 :=
      @power_ne_one 671467 2 ((671467-1)/29) [false,true,false,false,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h227 : (2 : ZMod 671467)^((671467-1)/227) ≠ 1 :=
      @power_ne_one 671467 2 ((671467-1)/227) [false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime29,h29,prime227,h227,True.intro⟩

theorem prime726841 : Nat.Prime 726841 := by
  apply prime_of_checked 726841 14 [2,2,2,3,3,3,5,673] (by decide +kernel)
  · exact @power_one 726841 14 (726841-1) [false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 726841)^((726841-1)/2) ≠ 1 :=
      @power_ne_one 726841 14 ((726841-1)/2) [false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 726841)^((726841-1)/3) ≠ 1 :=
      @power_ne_one 726841 14 ((726841-1)/3) [false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 726841)^((726841-1)/5) ≠ 1 :=
      @power_ne_one 726841 14 ((726841-1)/5) [false,false,false,true,true,false,true,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h673 : (14 : ZMod 726841)^((726841-1)/673) ≠ 1 :=
      @power_ne_one 726841 14 ((726841-1)/673) [false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime673,h673,True.intro⟩

theorem prime857431 : Nat.Prime 857431 := by
  apply prime_of_checked 857431 3 [2,3,3,5,7,1361] (by decide +kernel)
  · exact @power_one 857431 3 (857431-1) [false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 857431)^((857431-1)/2) ≠ 1 :=
      @power_ne_one 857431 3 ((857431-1)/2) [true,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 857431)^((857431-1)/3) ≠ 1 :=
      @power_ne_one 857431 3 ((857431-1)/3) [false,true,false,false,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 857431)^((857431-1)/5) ≠ 1 :=
      @power_ne_one 857431 3 ((857431-1)/5) [false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 857431)^((857431-1)/7) ≠ 1 :=
      @power_ne_one 857431 3 ((857431-1)/7) [false,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1361 : (3 : ZMod 857431)^((857431-1)/1361) ≠ 1 :=
      @power_ne_one 857431 3 ((857431-1)/1361) [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime1361,h1361,True.intro⟩

theorem prime926819 : Nat.Prime 926819 := by
  apply prime_of_checked 926819 2 [2,163,2843] (by decide +kernel)
  · exact @power_one 926819 2 (926819-1) [false,true,false,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 926819)^((926819-1)/2) ≠ 1 :=
      @power_ne_one 926819 2 ((926819-1)/2) [true,false,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 926819)^((926819-1)/163) ≠ 1 :=
      @power_ne_one 926819 2 ((926819-1)/163) [false,true,true,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2843 : (2 : ZMod 926819)^((926819-1)/2843) ≠ 1 :=
      @power_ne_one 926819 2 ((926819-1)/2843) [false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime163,h163,prime2843,h2843,True.intro⟩

theorem prime971357 : Nat.Prime 971357 := by
  apply prime_of_checked 971357 2 [2,2,19,12781] (by decide +kernel)
  · exact @power_one 971357 2 (971357-1) [false,false,true,true,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 971357)^((971357-1)/2) ≠ 1 :=
      @power_ne_one 971357 2 ((971357-1)/2) [false,true,true,true,false,true,false,false,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 971357)^((971357-1)/19) ≠ 1 :=
      @power_ne_one 971357 2 ((971357-1)/19) [false,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12781 : (2 : ZMod 971357)^((971357-1)/12781) ≠ 1 :=
      @power_ne_one 971357 2 ((971357-1)/12781) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime12781,h12781,True.intro⟩

theorem prime976669 : Nat.Prime 976669 := by
  apply prime_of_checked 976669 2 [2,2,3,7,7,11,151] (by decide +kernel)
  · exact @power_one 976669 2 (976669-1) [false,false,true,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 976669)^((976669-1)/2) ≠ 1 :=
      @power_ne_one 976669 2 ((976669-1)/2) [false,true,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 976669)^((976669-1)/3) ≠ 1 :=
      @power_ne_one 976669 2 ((976669-1)/3) [false,false,true,false,true,true,false,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 976669)^((976669-1)/7) ≠ 1 :=
      @power_ne_one 976669 2 ((976669-1)/7) [false,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 976669)^((976669-1)/11) ≠ 1 :=
      @power_ne_one 976669 2 ((976669-1)/11) [false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (2 : ZMod 976669)^((976669-1)/151) ≠ 1 :=
      @power_ne_one 976669 2 ((976669-1)/151) [false,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime11,h11,prime151,h151,True.intro⟩

theorem prime992441 : Nat.Prime 992441 := by
  apply prime_of_checked 992441 3 [2,2,2,5,43,577] (by decide +kernel)
  · exact @power_one 992441 3 (992441-1) [false,false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 992441)^((992441-1)/2) ≠ 1 :=
      @power_ne_one 992441 3 ((992441-1)/2) [false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 992441)^((992441-1)/5) ≠ 1 :=
      @power_ne_one 992441 3 ((992441-1)/5) [false,false,false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 992441)^((992441-1)/43) ≠ 1 :=
      @power_ne_one 992441 3 ((992441-1)/43) [false,false,false,true,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h577 : (3 : ZMod 992441)^((992441-1)/577) ≠ 1 :=
      @power_ne_one 992441 3 ((992441-1)/577) [false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime43,h43,prime577,h577,True.intro⟩

theorem prime1079251 : Nat.Prime 1079251 := by
  apply prime_of_checked 1079251 2 [2,3,5,5,5,1439] (by decide +kernel)
  · exact @power_one 1079251 2 (1079251-1) [false,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1079251)^((1079251-1)/2) ≠ 1 :=
      @power_ne_one 1079251 2 ((1079251-1)/2) [true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1079251)^((1079251-1)/3) ≠ 1 :=
      @power_ne_one 1079251 2 ((1079251-1)/3) [false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1079251)^((1079251-1)/5) ≠ 1 :=
      @power_ne_one 1079251 2 ((1079251-1)/5) [false,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1439 : (2 : ZMod 1079251)^((1079251-1)/1439) ≠ 1 :=
      @power_ne_one 1079251 2 ((1079251-1)/1439) [false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime5,h5,prime1439,h1439,True.intro⟩

theorem prime1164607 : Nat.Prime 1164607 := by
  apply prime_of_checked 1164607 5 [2,3,194101] (by decide +kernel)
  · exact @power_one 1164607 5 (1164607-1) [false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1164607)^((1164607-1)/2) ≠ 1 :=
      @power_ne_one 1164607 5 ((1164607-1)/2) [true,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1164607)^((1164607-1)/3) ≠ 1 :=
      @power_ne_one 1164607 5 ((1164607-1)/3) [false,true,false,true,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h194101 : (5 : ZMod 1164607)^((1164607-1)/194101) ≠ 1 :=
      @power_ne_one 1164607 5 ((1164607-1)/194101) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime194101,h194101,True.intro⟩

theorem prime1283027 : Nat.Prime 1283027 := by
  apply prime_of_checked 1283027 2 [2,641513] (by decide +kernel)
  · exact @power_one 1283027 2 (1283027-1) [false,true,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1283027)^((1283027-1)/2) ≠ 1 :=
      @power_ne_one 1283027 2 ((1283027-1)/2) [true,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h641513 : (2 : ZMod 1283027)^((1283027-1)/641513) ≠ 1 :=
      @power_ne_one 1283027 2 ((1283027-1)/641513) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime641513,h641513,True.intro⟩

theorem prime1565261 : Nat.Prime 1565261 := by
  apply prime_of_checked 1565261 2 [2,2,5,61,1283] (by decide +kernel)
  · exact @power_one 1565261 2 (1565261-1) [false,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1565261)^((1565261-1)/2) ≠ 1 :=
      @power_ne_one 1565261 2 ((1565261-1)/2) [false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1565261)^((1565261-1)/5) ≠ 1 :=
      @power_ne_one 1565261 2 ((1565261-1)/5) [false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 1565261)^((1565261-1)/61) ≠ 1 :=
      @power_ne_one 1565261 2 ((1565261-1)/61) [false,false,true,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1283 : (2 : ZMod 1565261)^((1565261-1)/1283) ≠ 1 :=
      @power_ne_one 1565261 2 ((1565261-1)/1283) [false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime61,h61,prime1283,h1283,True.intro⟩

theorem prime1602553 : Nat.Prime 1602553 := by
  apply prime_of_checked 1602553 5 [2,2,2,3,7,9539] (by decide +kernel)
  · exact @power_one 1602553 5 (1602553-1) [false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1602553)^((1602553-1)/2) ≠ 1 :=
      @power_ne_one 1602553 5 ((1602553-1)/2) [false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1602553)^((1602553-1)/3) ≠ 1 :=
      @power_ne_one 1602553 5 ((1602553-1)/3) [false,false,false,true,false,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 1602553)^((1602553-1)/7) ≠ 1 :=
      @power_ne_one 1602553 5 ((1602553-1)/7) [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9539 : (5 : ZMod 1602553)^((1602553-1)/9539) ≠ 1 :=
      @power_ne_one 1602553 5 ((1602553-1)/9539) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime9539,h9539,True.intro⟩

theorem prime1605431 : Nat.Prime 1605431 := by
  apply prime_of_checked 1605431 7 [2,5,37,4339] (by decide +kernel)
  · exact @power_one 1605431 7 (1605431-1) [false,true,true,false,true,true,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1605431)^((1605431-1)/2) ≠ 1 :=
      @power_ne_one 1605431 7 ((1605431-1)/2) [true,true,false,true,true,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1605431)^((1605431-1)/5) ≠ 1 :=
      @power_ne_one 1605431 7 ((1605431-1)/5) [false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 1605431)^((1605431-1)/37) ≠ 1 :=
      @power_ne_one 1605431 7 ((1605431-1)/37) [false,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4339 : (7 : ZMod 1605431)^((1605431-1)/4339) ≠ 1 :=
      @power_ne_one 1605431 7 ((1605431-1)/4339) [false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime37,h37,prime4339,h4339,True.intro⟩

theorem prime1668001 : Nat.Prime 1668001 := by
  apply prime_of_checked 1668001 7 [2,2,2,2,2,3,5,5,5,139] (by decide +kernel)
  · exact @power_one 1668001 7 (1668001-1) [false,false,false,false,false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 1668001)^((1668001-1)/2) ≠ 1 :=
      @power_ne_one 1668001 7 ((1668001-1)/2) [false,false,false,false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 1668001)^((1668001-1)/3) ≠ 1 :=
      @power_ne_one 1668001 7 ((1668001-1)/3) [false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 1668001)^((1668001-1)/5) ≠ 1 :=
      @power_ne_one 1668001 7 ((1668001-1)/5) [false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (7 : ZMod 1668001)^((1668001-1)/139) ≠ 1 :=
      @power_ne_one 1668001 7 ((1668001-1)/139) [false,false,false,false,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime5,h5,prime139,h139,True.intro⟩

theorem prime1670687 : Nat.Prime 1670687 := by
  apply prime_of_checked 1670687 5 [2,293,2851] (by decide +kernel)
  · exact @power_one 1670687 5 (1670687-1) [false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1670687)^((1670687-1)/2) ≠ 1 :=
      @power_ne_one 1670687 5 ((1670687-1)/2) [true,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h293 : (5 : ZMod 1670687)^((1670687-1)/293) ≠ 1 :=
      @power_ne_one 1670687 5 ((1670687-1)/293) [false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2851 : (5 : ZMod 1670687)^((1670687-1)/2851) ≠ 1 :=
      @power_ne_one 1670687 5 ((1670687-1)/2851) [false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime293,h293,prime2851,h2851,True.intro⟩

theorem prime1731937 : Nat.Prime 1731937 := by
  apply prime_of_checked 1731937 10 [2,2,2,2,2,3,18041] (by decide +kernel)
  · exact @power_one 1731937 10 (1731937-1) [false,false,false,false,false,true,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 1731937)^((1731937-1)/2) ≠ 1 :=
      @power_ne_one 1731937 10 ((1731937-1)/2) [false,false,false,false,true,true,false,true,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 1731937)^((1731937-1)/3) ≠ 1 :=
      @power_ne_one 1731937 10 ((1731937-1)/3) [false,false,false,false,false,true,false,false,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18041 : (10 : ZMod 1731937)^((1731937-1)/18041) ≠ 1 :=
      @power_ne_one 1731937 10 ((1731937-1)/18041) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime18041,h18041,True.intro⟩

theorem prime1793921 : Nat.Prime 1793921 := by
  apply prime_of_checked 1793921 3 [2,2,2,2,2,2,2,5,2803] (by decide +kernel)
  · exact @power_one 1793921 3 (1793921-1) [false,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1793921)^((1793921-1)/2) ≠ 1 :=
      @power_ne_one 1793921 3 ((1793921-1)/2) [false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1793921)^((1793921-1)/5) ≠ 1 :=
      @power_ne_one 1793921 3 ((1793921-1)/5) [false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2803 : (3 : ZMod 1793921)^((1793921-1)/2803) ≠ 1 :=
      @power_ne_one 1793921 3 ((1793921-1)/2803) [false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime2803,h2803,True.intro⟩

theorem prime2350723 : Nat.Prime 2350723 := by
  apply prime_of_checked 2350723 2 [2,3,11,35617] (by decide +kernel)
  · exact @power_one 2350723 2 (2350723-1) [false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2350723)^((2350723-1)/2) ≠ 1 :=
      @power_ne_one 2350723 2 ((2350723-1)/2) [true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2350723)^((2350723-1)/3) ≠ 1 :=
      @power_ne_one 2350723 2 ((2350723-1)/3) [false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2350723)^((2350723-1)/11) ≠ 1 :=
      @power_ne_one 2350723 2 ((2350723-1)/11) [false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h35617 : (2 : ZMod 2350723)^((2350723-1)/35617) ≠ 1 :=
      @power_ne_one 2350723 2 ((2350723-1)/35617) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime35617,h35617,True.intro⟩

theorem prime2522909 : Nat.Prime 2522909 := by
  apply prime_of_checked 2522909 2 [2,2,151,4177] (by decide +kernel)
  · exact @power_one 2522909 2 (2522909-1) [false,false,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2522909)^((2522909-1)/2) ≠ 1 :=
      @power_ne_one 2522909 2 ((2522909-1)/2) [false,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (2 : ZMod 2522909)^((2522909-1)/151) ≠ 1 :=
      @power_ne_one 2522909 2 ((2522909-1)/151) [false,false,true,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4177 : (2 : ZMod 2522909)^((2522909-1)/4177) ≠ 1 :=
      @power_ne_one 2522909 2 ((2522909-1)/4177) [false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime151,h151,prime4177,h4177,True.intro⟩

theorem prime2582161 : Nat.Prime 2582161 := by
  apply prime_of_checked 2582161 34 [2,2,2,2,3,5,7,29,53] (by decide +kernel)
  · exact @power_one 2582161 34 (2582161-1) [false,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (34 : ZMod 2582161)^((2582161-1)/2) ≠ 1 :=
      @power_ne_one 2582161 34 ((2582161-1)/2) [false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (34 : ZMod 2582161)^((2582161-1)/3) ≠ 1 :=
      @power_ne_one 2582161 34 ((2582161-1)/3) [false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (34 : ZMod 2582161)^((2582161-1)/5) ≠ 1 :=
      @power_ne_one 2582161 34 ((2582161-1)/5) [false,false,false,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (34 : ZMod 2582161)^((2582161-1)/7) ≠ 1 :=
      @power_ne_one 2582161 34 ((2582161-1)/7) [false,false,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (34 : ZMod 2582161)^((2582161-1)/29) ≠ 1 :=
      @power_ne_one 2582161 34 ((2582161-1)/29) [false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (34 : ZMod 2582161)^((2582161-1)/53) ≠ 1 :=
      @power_ne_one 2582161 34 ((2582161-1)/53) [false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime29,h29,prime53,h53,True.intro⟩

theorem prime3091087 : Nat.Prime 3091087 := by
  apply prime_of_checked 3091087 3 [2,3,3,83,2069] (by decide +kernel)
  · exact @power_one 3091087 3 (3091087-1) [false,true,true,true,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 3091087)^((3091087-1)/2) ≠ 1 :=
      @power_ne_one 3091087 3 ((3091087-1)/2) [true,true,true,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 3091087)^((3091087-1)/3) ≠ 1 :=
      @power_ne_one 3091087 3 ((3091087-1)/3) [false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 3091087)^((3091087-1)/83) ≠ 1 :=
      @power_ne_one 3091087 3 ((3091087-1)/83) [false,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2069 : (3 : ZMod 3091087)^((3091087-1)/2069) ≠ 1 :=
      @power_ne_one 3091087 3 ((3091087-1)/2069) [false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime83,h83,prime2069,h2069,True.intro⟩

end A154258.ThreePrime71503
