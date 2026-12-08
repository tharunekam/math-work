import KernelPratt
import FourthPratt001
import FourthPratt037
import FourthPratt017
import FourthPratt002
import FourthPratt005
import FourthPratt023
import FourthPratt004
import FourthPratt003
import FourthPratt010
import FourthPratt006
import FourthPratt007

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2984131480027 : Nat.Prime 2984131480027 := by
  apply prime_of_checked 2984131480027 2 [2,3,11699,42512629] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2984131480027)^((2984131480027-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2984131480027)^((2984131480027-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11699 : (2 : ZMod 2984131480027)^((2984131480027-1)/11699)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h42512629 : (2 : ZMod 2984131480027)^((2984131480027-1)/42512629)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11699,h11699,prime_42512629,h42512629,True.intro⟩

theorem prime_17923 : Nat.Prime 17923 := by
  apply prime_of_checked 17923 2 [2,3,29,103] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 17923)^((17923-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 17923)^((17923-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 17923)^((17923-1)/29)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 17923)^((17923-1)/103)≠1 := power_ne_one [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29,h29,prime_103,h103,True.intro⟩

theorem prime_27847 : Nat.Prime 27847 := by
  apply prime_of_checked 27847 6 [2,3,3,7,13,17] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 27847)^((27847-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 27847)^((27847-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 27847)^((27847-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 27847)^((27847-1)/13)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 27847)^((27847-1)/17)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_7,h7,prime_13,h13,prime_17,h17,True.intro⟩

theorem prime_2979637632571 : Nat.Prime 2979637632571 := by
  apply prime_of_checked 2979637632571 13 [2,3,5,199,17923,27847] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2979637632571)^((2979637632571-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2979637632571)^((2979637632571-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 2979637632571)^((2979637632571-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (13 : ZMod 2979637632571)^((2979637632571-1)/199)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,false,true,false,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17923 : (13 : ZMod 2979637632571)^((2979637632571-1)/17923)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h27847 : (13 : ZMod 2979637632571)^((2979637632571-1)/27847)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_199,h199,prime_17923,h17923,prime_27847,h27847,True.intro⟩

theorem prime_281 : Nat.Prime 281 := by
  decide +kernel

theorem prime_6949 : Nat.Prime 6949 := by
  decide +kernel

theorem prime_152879 : Nat.Prime 152879 := by
  apply prime_of_checked 152879 11 [2,11,6949] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 152879)^((152879-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 152879)^((152879-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6949 : (11 : ZMod 152879)^((152879-1)/6949)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_6949,h6949,True.intro⟩

theorem prime_3057581 : Nat.Prime 3057581 := by
  apply prime_of_checked 3057581 3 [2,2,5,152879] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3057581)^((3057581-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3057581)^((3057581-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h152879 : (3 : ZMod 3057581)^((3057581-1)/152879)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_152879,h152879,True.intro⟩

theorem prime_6115163 : Nat.Prime 6115163 := by
  apply prime_of_checked 6115163 2 [2,3057581] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6115163)^((6115163-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3057581 : (2 : ZMod 6115163)^((6115163-1)/3057581)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3057581,h3057581,True.intro⟩

theorem prime_2979637632403 : Nat.Prime 2979637632403 := by
  apply prime_of_checked 2979637632403 2 [2,3,17,17,281,6115163] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2979637632403)^((2979637632403-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2979637632403)^((2979637632403-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2979637632403)^((2979637632403-1)/17)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (2 : ZMod 2979637632403)^((2979637632403-1)/281)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6115163 : (2 : ZMod 2979637632403)^((2979637632403-1)/6115163)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_17,h17,prime_281,h281,prime_6115163,h6115163,True.intro⟩

theorem prime_1427 : Nat.Prime 1427 := by
  decide +kernel

theorem prime_17957 : Nat.Prime 17957 := by
  apply prime_of_checked 17957 2 [2,2,67,67] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 17957)^((17957-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 17957)^((17957-1)/67)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_67,h67,prime_67,h67,True.intro⟩

theorem prime_646453 : Nat.Prime 646453 := by
  apply prime_of_checked 646453 2 [2,2,3,3,17957] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 646453)^((646453-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 646453)^((646453-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17957 : (2 : ZMod 646453)^((646453-1)/17957)≠1 := power_ne_one [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_17957,h17957,True.intro⟩

theorem prime_2979637632131 : Nat.Prime 2979637632131 := by
  apply prime_of_checked 2979637632131 2 [2,5,17,19,1427,646453] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2979637632131)^((2979637632131-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2979637632131)^((2979637632131-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2979637632131)^((2979637632131-1)/17)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,true,false,true,true,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2979637632131)^((2979637632131-1)/19)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1427 : (2 : ZMod 2979637632131)^((2979637632131-1)/1427)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h646453 : (2 : ZMod 2979637632131)^((2979637632131-1)/646453)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_17,h17,prime_19,h19,prime_1427,h1427,prime_646453,h646453,True.intro⟩

theorem prime_36529 : Nat.Prime 36529 := by
  apply prime_of_checked 36529 7 [2,2,2,2,3,761] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 36529)^((36529-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 36529)^((36529-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (7 : ZMod 36529)^((36529-1)/761)≠1 := power_ne_one [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_761,h761,True.intro⟩

theorem prime_2978816408923 : Nat.Prime 2978816408923 := by
  apply prime_of_checked 2978816408923 5 [2,3,163,199,419,36529] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2978816408923)^((2978816408923-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2978816408923)^((2978816408923-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h163 : (5 : ZMod 2978816408923)^((2978816408923-1)/163)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (5 : ZMod 2978816408923)^((2978816408923-1)/199)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h419 : (5 : ZMod 2978816408923)^((2978816408923-1)/419)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h36529 : (5 : ZMod 2978816408923)^((2978816408923-1)/36529)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_163,h163,prime_199,h199,prime_419,h419,prime_36529,h36529,True.intro⟩

theorem prime_1459 : Nat.Prime 1459 := by
  decide +kernel

theorem prime_40853 : Nat.Prime 40853 := by
  apply prime_of_checked 40853 2 [2,2,7,1459] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 40853)^((40853-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 40853)^((40853-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1459 : (2 : ZMod 40853)^((40853-1)/1459)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_1459,h1459,True.intro⟩

theorem prime_2961422612867 : Nat.Prime 2961422612867 := by
  apply prime_of_checked 2961422612867 2 [2,41,71,12451,40853] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2961422612867)^((2961422612867-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 2961422612867)^((2961422612867-1)/41)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,false,true,false,true,false,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2961422612867)^((2961422612867-1)/71)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12451 : (2 : ZMod 2961422612867)^((2961422612867-1)/12451)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h40853 : (2 : ZMod 2961422612867)^((2961422612867-1)/40853)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_41,h41,prime_71,h71,prime_12451,h12451,prime_40853,h40853,True.intro⟩

theorem prime_293 : Nat.Prime 293 := by
  decide +kernel

theorem prime_44537 : Nat.Prime 44537 := by
  apply prime_of_checked 44537 3 [2,2,2,19,293] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 44537)^((44537-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 44537)^((44537-1)/19)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (3 : ZMod 44537)^((44537-1)/293)≠1 := power_ne_one [false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_293,h293,True.intro⟩

theorem prime_692641 : Nat.Prime 692641 := by
  apply prime_of_checked 692641 17 [2,2,2,2,2,3,3,5,13,37] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 692641)^((692641-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 692641)^((692641-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 692641)^((692641-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (17 : ZMod 692641)^((692641-1)/13)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (17 : ZMod 692641)^((692641-1)/37)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_13,h13,prime_37,h37,True.intro⟩

theorem prime_2961422612833 : Nat.Prime 2961422612833 := by
  apply prime_of_checked 2961422612833 5 [2,2,2,2,2,3,44537,692641] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2961422612833)^((2961422612833-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2961422612833)^((2961422612833-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h44537 : (5 : ZMod 2961422612833)^((2961422612833-1)/44537)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h692641 : (5 : ZMod 2961422612833)^((2961422612833-1)/692641)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_44537,h44537,prime_692641,h692641,True.intro⟩

theorem prime_9587 : Nat.Prime 9587 := by
  decide +kernel

theorem prime_18077 : Nat.Prime 18077 := by
  apply prime_of_checked 18077 2 [2,2,4519] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18077)^((18077-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4519 : (2 : ZMod 18077)^((18077-1)/4519)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_4519,h4519,True.intro⟩

theorem prime_6435413 : Nat.Prime 6435413 := by
  apply prime_of_checked 6435413 2 [2,2,89,18077] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 6435413)^((6435413-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 6435413)^((6435413-1)/89)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18077 : (2 : ZMod 6435413)^((6435413-1)/18077)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_89,h89,prime_18077,h18077,True.intro⟩

theorem prime_2961422612689 : Nat.Prime 2961422612689 := by
  apply prime_of_checked 2961422612689 11 [2,2,2,2,3,9587,6435413] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2961422612689)^((2961422612689-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2961422612689)^((2961422612689-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9587 : (11 : ZMod 2961422612689)^((2961422612689-1)/9587)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6435413 : (11 : ZMod 2961422612689)^((2961422612689-1)/6435413)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_9587,h9587,prime_6435413,h6435413,True.intro⟩

theorem prime_1451 : Nat.Prime 1451 := by
  decide +kernel

theorem prime_11544157 : Nat.Prime 11544157 := by
  apply prime_of_checked 11544157 5 [2,2,3,3,13,17,1451] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 11544157)^((11544157-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 11544157)^((11544157-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,true,false,true,true,true,false,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 11544157)^((11544157-1)/13)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 11544157)^((11544157-1)/17)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1451 : (5 : ZMod 11544157)^((11544157-1)/1451)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_17,h17,prime_1451,h1451,True.intro⟩

theorem prime_2961422595211 : Nat.Prime 2961422595211 := by
  apply prime_of_checked 2961422595211 11 [2,3,5,17,503,11544157] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2961422595211)^((2961422595211-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2961422595211)^((2961422595211-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 2961422595211)^((2961422595211-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (11 : ZMod 2961422595211)^((2961422595211-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h503 : (11 : ZMod 2961422595211)^((2961422595211-1)/503)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11544157 : (11 : ZMod 2961422595211)^((2961422595211-1)/11544157)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_17,h17,prime_503,h503,prime_11544157,h11544157,True.intro⟩

theorem prime_424231 : Nat.Prime 424231 := by
  apply prime_of_checked 424231 6 [2,3,5,79,179] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 424231)^((424231-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 424231)^((424231-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 424231)^((424231-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (6 : ZMod 424231)^((424231-1)/79)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (6 : ZMod 424231)^((424231-1)/179)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_79,h79,prime_179,h179,True.intro⟩

theorem prime_2961383524753 : Nat.Prime 2961383524753 := by
  apply prime_of_checked 2961383524753 5 [2,2,2,2,3,23,6323,424231] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2961383524753)^((2961383524753-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2961383524753)^((2961383524753-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 2961383524753)^((2961383524753-1)/23)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6323 : (5 : ZMod 2961383524753)^((2961383524753-1)/6323)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h424231 : (5 : ZMod 2961383524753)^((2961383524753-1)/424231)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_23,h23,prime_6323,h6323,prime_424231,h424231,True.intro⟩

theorem prime_7193 : Nat.Prime 7193 := by
  decide +kernel

theorem prime_3769133 : Nat.Prime 3769133 := by
  apply prime_of_checked 3769133 2 [2,2,131,7193] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3769133)^((3769133-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (2 : ZMod 3769133)^((3769133-1)/131)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7193 : (2 : ZMod 3769133)^((3769133-1)/7193)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_131,h131,prime_7193,h7193,True.intro⟩

theorem prime_2961257032781 : Nat.Prime 2961257032781 := by
  apply prime_of_checked 2961257032781 2 [2,2,5,163,241,3769133] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2961257032781)^((2961257032781-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2961257032781)^((2961257032781-1)/5)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,false,true,false,false,true,false,true,true,true,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 2961257032781)^((2961257032781-1)/163)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 2961257032781)^((2961257032781-1)/241)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3769133 : (2 : ZMod 2961257032781)^((2961257032781-1)/3769133)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_163,h163,prime_241,h241,prime_3769133,h3769133,True.intro⟩

end A154258.FourthWindowPrimes
