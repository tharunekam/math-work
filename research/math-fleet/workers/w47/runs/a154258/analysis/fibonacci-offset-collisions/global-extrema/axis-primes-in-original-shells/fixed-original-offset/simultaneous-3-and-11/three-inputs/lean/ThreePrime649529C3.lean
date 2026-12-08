import Mathlib
import ThreePrime649529C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime1123 : Nat.Prime 1123 := by
  apply prime_of_checked 1123 2 [2,3,11,17] (by decide +kernel)
  · exact @power_one 1123 2 (1123-1) [false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1123)^((1123-1)/2) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/2) [true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1123)^((1123-1)/3) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/3) [false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 1123)^((1123-1)/11) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/11) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1123)^((1123-1)/17) ≠ 1 :=
      @power_ne_one 1123 2 ((1123-1)/17) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime17,h17,True.intro⟩

theorem prime1129 : Nat.Prime 1129 := by
  apply prime_of_checked 1129 11 [2,2,2,3,47] (by decide +kernel)
  · exact @power_one 1129 11 (1129-1) [false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 1129)^((1129-1)/2) ≠ 1 :=
      @power_ne_one 1129 11 ((1129-1)/2) [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 1129)^((1129-1)/3) ≠ 1 :=
      @power_ne_one 1129 11 ((1129-1)/3) [false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (11 : ZMod 1129)^((1129-1)/47) ≠ 1 :=
      @power_ne_one 1129 11 ((1129-1)/47) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime47,h47,True.intro⟩

theorem prime1153 : Nat.Prime 1153 := by
  apply prime_of_checked 1153 5 [2,2,2,2,2,2,2,3,3] (by decide +kernel)
  · exact @power_one 1153 5 (1153-1) [false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1153)^((1153-1)/2) ≠ 1 :=
      @power_ne_one 1153 5 ((1153-1)/2) [false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 1153)^((1153-1)/3) ≠ 1 :=
      @power_ne_one 1153 5 ((1153-1)/3) [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,True.intro⟩

theorem prime1171 : Nat.Prime 1171 := by
  apply prime_of_checked 1171 2 [2,3,3,5,13] (by decide +kernel)
  · exact @power_one 1171 2 (1171-1) [false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1171)^((1171-1)/2) ≠ 1 :=
      @power_ne_one 1171 2 ((1171-1)/2) [true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1171)^((1171-1)/3) ≠ 1 :=
      @power_ne_one 1171 2 ((1171-1)/3) [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1171)^((1171-1)/5) ≠ 1 :=
      @power_ne_one 1171 2 ((1171-1)/5) [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1171)^((1171-1)/13) ≠ 1 :=
      @power_ne_one 1171 2 ((1171-1)/13) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime13,h13,True.intro⟩

theorem prime1213 : Nat.Prime 1213 := by
  apply prime_of_checked 1213 2 [2,2,3,101] (by decide +kernel)
  · exact @power_one 1213 2 (1213-1) [false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1213)^((1213-1)/2) ≠ 1 :=
      @power_ne_one 1213 2 ((1213-1)/2) [false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1213)^((1213-1)/3) ≠ 1 :=
      @power_ne_one 1213 2 ((1213-1)/3) [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 1213)^((1213-1)/101) ≠ 1 :=
      @power_ne_one 1213 2 ((1213-1)/101) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime101,h101,True.intro⟩

theorem prime1231 : Nat.Prime 1231 := by
  apply prime_of_checked 1231 3 [2,3,5,41] (by decide +kernel)
  · exact @power_one 1231 3 (1231-1) [false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1231)^((1231-1)/2) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/2) [true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1231)^((1231-1)/3) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/3) [false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1231)^((1231-1)/5) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/5) [false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 1231)^((1231-1)/41) ≠ 1 :=
      @power_ne_one 1231 3 ((1231-1)/41) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime41,h41,True.intro⟩

theorem prime1237 : Nat.Prime 1237 := by
  apply prime_of_checked 1237 2 [2,2,3,103] (by decide +kernel)
  · exact @power_one 1237 2 (1237-1) [false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1237)^((1237-1)/2) ≠ 1 :=
      @power_ne_one 1237 2 ((1237-1)/2) [false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1237)^((1237-1)/3) ≠ 1 :=
      @power_ne_one 1237 2 ((1237-1)/3) [false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 1237)^((1237-1)/103) ≠ 1 :=
      @power_ne_one 1237 2 ((1237-1)/103) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime103,h103,True.intro⟩

theorem prime1279 : Nat.Prime 1279 := by
  apply prime_of_checked 1279 3 [2,3,3,71] (by decide +kernel)
  · exact @power_one 1279 3 (1279-1) [false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1279)^((1279-1)/2) ≠ 1 :=
      @power_ne_one 1279 3 ((1279-1)/2) [true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1279)^((1279-1)/3) ≠ 1 :=
      @power_ne_one 1279 3 ((1279-1)/3) [false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 1279)^((1279-1)/71) ≠ 1 :=
      @power_ne_one 1279 3 ((1279-1)/71) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime71,h71,True.intro⟩

theorem prime1289 : Nat.Prime 1289 := by
  apply prime_of_checked 1289 6 [2,2,2,7,23] (by decide +kernel)
  · exact @power_one 1289 6 (1289-1) [false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 1289)^((1289-1)/2) ≠ 1 :=
      @power_ne_one 1289 6 ((1289-1)/2) [false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 1289)^((1289-1)/7) ≠ 1 :=
      @power_ne_one 1289 6 ((1289-1)/7) [false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 1289)^((1289-1)/23) ≠ 1 :=
      @power_ne_one 1289 6 ((1289-1)/23) [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime23,h23,True.intro⟩

theorem prime1367 : Nat.Prime 1367 := by
  apply prime_of_checked 1367 5 [2,683] (by decide +kernel)
  · exact @power_one 1367 5 (1367-1) [false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 1367)^((1367-1)/2) ≠ 1 :=
      @power_ne_one 1367 5 ((1367-1)/2) [true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h683 : (5 : ZMod 1367)^((1367-1)/683) ≠ 1 :=
      @power_ne_one 1367 5 ((1367-1)/683) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime683,h683,True.intro⟩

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

theorem prime1459 : Nat.Prime 1459 := by
  apply prime_of_checked 1459 3 [2,3,3,3,3,3,3] (by decide +kernel)
  · exact @power_one 1459 3 (1459-1) [false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1459)^((1459-1)/2) ≠ 1 :=
      @power_ne_one 1459 3 ((1459-1)/2) [true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1459)^((1459-1)/3) ≠ 1 :=
      @power_ne_one 1459 3 ((1459-1)/3) [false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,True.intro⟩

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

theorem prime1567 : Nat.Prime 1567 := by
  apply prime_of_checked 1567 3 [2,3,3,3,29] (by decide +kernel)
  · exact @power_one 1567 3 (1567-1) [false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1567)^((1567-1)/2) ≠ 1 :=
      @power_ne_one 1567 3 ((1567-1)/2) [true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1567)^((1567-1)/3) ≠ 1 :=
      @power_ne_one 1567 3 ((1567-1)/3) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 1567)^((1567-1)/29) ≠ 1 :=
      @power_ne_one 1567 3 ((1567-1)/29) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime29,h29,True.intro⟩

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

theorem prime1667 : Nat.Prime 1667 := by
  apply prime_of_checked 1667 2 [2,7,7,17] (by decide +kernel)
  · exact @power_one 1667 2 (1667-1) [false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1667)^((1667-1)/2) ≠ 1 :=
      @power_ne_one 1667 2 ((1667-1)/2) [true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 1667)^((1667-1)/7) ≠ 1 :=
      @power_ne_one 1667 2 ((1667-1)/7) [false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1667)^((1667-1)/17) ≠ 1 :=
      @power_ne_one 1667 2 ((1667-1)/17) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime17,h17,True.intro⟩

theorem prime1721 : Nat.Prime 1721 := by
  apply prime_of_checked 1721 3 [2,2,2,5,43] (by decide +kernel)
  · exact @power_one 1721 3 (1721-1) [false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1721)^((1721-1)/2) ≠ 1 :=
      @power_ne_one 1721 3 ((1721-1)/2) [false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1721)^((1721-1)/5) ≠ 1 :=
      @power_ne_one 1721 3 ((1721-1)/5) [false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 1721)^((1721-1)/43) ≠ 1 :=
      @power_ne_one 1721 3 ((1721-1)/43) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime43,h43,True.intro⟩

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

theorem prime1889 : Nat.Prime 1889 := by
  apply prime_of_checked 1889 3 [2,2,2,2,2,59] (by decide +kernel)
  · exact @power_one 1889 3 (1889-1) [false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1889)^((1889-1)/2) ≠ 1 :=
      @power_ne_one 1889 3 ((1889-1)/2) [false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 1889)^((1889-1)/59) ≠ 1 :=
      @power_ne_one 1889 3 ((1889-1)/59) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime59,h59,True.intro⟩

theorem prime1973 : Nat.Prime 1973 := by
  apply prime_of_checked 1973 2 [2,2,17,29] (by decide +kernel)
  · exact @power_one 1973 2 (1973-1) [false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1973)^((1973-1)/2) ≠ 1 :=
      @power_ne_one 1973 2 ((1973-1)/2) [false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1973)^((1973-1)/17) ≠ 1 :=
      @power_ne_one 1973 2 ((1973-1)/17) [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 1973)^((1973-1)/29) ≠ 1 :=
      @power_ne_one 1973 2 ((1973-1)/29) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime17,h17,prime29,h29,True.intro⟩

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

theorem prime2099 : Nat.Prime 2099 := by
  apply prime_of_checked 2099 2 [2,1049] (by decide +kernel)
  · exact @power_one 2099 2 (2099-1) [false,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2099)^((2099-1)/2) ≠ 1 :=
      @power_ne_one 2099 2 ((2099-1)/2) [true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1049 : (2 : ZMod 2099)^((2099-1)/1049) ≠ 1 :=
      @power_ne_one 2099 2 ((2099-1)/1049) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1049,h1049,True.intro⟩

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

theorem prime2273 : Nat.Prime 2273 := by
  apply prime_of_checked 2273 3 [2,2,2,2,2,71] (by decide +kernel)
  · exact @power_one 2273 3 (2273-1) [false,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2273)^((2273-1)/2) ≠ 1 :=
      @power_ne_one 2273 3 ((2273-1)/2) [false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 2273)^((2273-1)/71) ≠ 1 :=
      @power_ne_one 2273 3 ((2273-1)/71) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime71,h71,True.intro⟩

theorem prime2293 : Nat.Prime 2293 := by
  apply prime_of_checked 2293 2 [2,2,3,191] (by decide +kernel)
  · exact @power_one 2293 2 (2293-1) [false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2293)^((2293-1)/2) ≠ 1 :=
      @power_ne_one 2293 2 ((2293-1)/2) [false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2293)^((2293-1)/3) ≠ 1 :=
      @power_ne_one 2293 2 ((2293-1)/3) [false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 2293)^((2293-1)/191) ≠ 1 :=
      @power_ne_one 2293 2 ((2293-1)/191) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime191,h191,True.intro⟩

theorem prime2377 : Nat.Prime 2377 := by
  apply prime_of_checked 2377 5 [2,2,2,3,3,3,11] (by decide +kernel)
  · exact @power_one 2377 5 (2377-1) [false,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2377)^((2377-1)/2) ≠ 1 :=
      @power_ne_one 2377 5 ((2377-1)/2) [false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2377)^((2377-1)/3) ≠ 1 :=
      @power_ne_one 2377 5 ((2377-1)/3) [false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2377)^((2377-1)/11) ≠ 1 :=
      @power_ne_one 2377 5 ((2377-1)/11) [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime11,h11,True.intro⟩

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

theorem prime2441 : Nat.Prime 2441 := by
  apply prime_of_checked 2441 6 [2,2,2,5,61] (by decide +kernel)
  · exact @power_one 2441 6 (2441-1) [false,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 2441)^((2441-1)/2) ≠ 1 :=
      @power_ne_one 2441 6 ((2441-1)/2) [false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2441)^((2441-1)/5) ≠ 1 :=
      @power_ne_one 2441 6 ((2441-1)/5) [false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (6 : ZMod 2441)^((2441-1)/61) ≠ 1 :=
      @power_ne_one 2441 6 ((2441-1)/61) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime61,h61,True.intro⟩

theorem prime2657 : Nat.Prime 2657 := by
  apply prime_of_checked 2657 3 [2,2,2,2,2,83] (by decide +kernel)
  · exact @power_one 2657 3 (2657-1) [false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2657)^((2657-1)/2) ≠ 1 :=
      @power_ne_one 2657 3 ((2657-1)/2) [false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 2657)^((2657-1)/83) ≠ 1 :=
      @power_ne_one 2657 3 ((2657-1)/83) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime83,h83,True.intro⟩

theorem prime2693 : Nat.Prime 2693 := by
  apply prime_of_checked 2693 2 [2,2,673] (by decide +kernel)
  · exact @power_one 2693 2 (2693-1) [false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 2693)^((2693-1)/2) ≠ 1 :=
      @power_ne_one 2693 2 ((2693-1)/2) [false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h673 : (2 : ZMod 2693)^((2693-1)/673) ≠ 1 :=
      @power_ne_one 2693 2 ((2693-1)/673) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime673,h673,True.intro⟩

theorem prime2719 : Nat.Prime 2719 := by
  apply prime_of_checked 2719 3 [2,3,3,151] (by decide +kernel)
  · exact @power_one 2719 3 (2719-1) [false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2719)^((2719-1)/2) ≠ 1 :=
      @power_ne_one 2719 3 ((2719-1)/2) [true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2719)^((2719-1)/3) ≠ 1 :=
      @power_ne_one 2719 3 ((2719-1)/3) [false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 2719)^((2719-1)/151) ≠ 1 :=
      @power_ne_one 2719 3 ((2719-1)/151) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime151,h151,True.intro⟩

theorem prime2767 : Nat.Prime 2767 := by
  apply prime_of_checked 2767 3 [2,3,461] (by decide +kernel)
  · exact @power_one 2767 3 (2767-1) [false,true,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 2767)^((2767-1)/2) ≠ 1 :=
      @power_ne_one 2767 3 ((2767-1)/2) [true,true,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2767)^((2767-1)/3) ≠ 1 :=
      @power_ne_one 2767 3 ((2767-1)/3) [false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h461 : (3 : ZMod 2767)^((2767-1)/461) ≠ 1 :=
      @power_ne_one 2767 3 ((2767-1)/461) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime461,h461,True.intro⟩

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

end A154258.ThreePrime649529
