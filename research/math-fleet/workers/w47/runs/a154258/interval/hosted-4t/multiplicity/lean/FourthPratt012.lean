import KernelPratt
import FourthPratt001
import FourthPratt011
import FourthPratt005
import FourthPratt006
import FourthPratt003
import FourthPratt008
import FourthPratt002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2960986480213 : Nat.Prime 2960986480213 := by
  apply prime_of_checked 2960986480213 2 [2,2,3,246748873351] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2960986480213)^((2960986480213-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2960986480213)^((2960986480213-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h246748873351 : (2 : ZMod 2960986480213)^((2960986480213-1)/246748873351)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_246748873351,h246748873351,True.intro⟩

theorem prime_11173 : Nat.Prime 11173 := by
  apply prime_of_checked 11173 5 [2,2,3,7,7,19] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 11173)^((11173-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 11173)^((11173-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 11173)^((11173-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 11173)^((11173-1)/19)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_19,h19,True.intro⟩

theorem prime_152623 : Nat.Prime 152623 := by
  apply prime_of_checked 152623 5 [2,3,3,61,139] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 152623)^((152623-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 152623)^((152623-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 152623)^((152623-1)/61)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (5 : ZMod 152623)^((152623-1)/139)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_61,h61,prime_139,h139,True.intro⟩

theorem prime_122778488089 : Nat.Prime 122778488089 := by
  apply prime_of_checked 122778488089 7 [2,2,2,3,3,11173,152623] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 122778488089)^((122778488089-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 122778488089)^((122778488089-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11173 : (7 : ZMod 122778488089)^((122778488089-1)/11173)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h152623 : (7 : ZMod 122778488089)^((122778488089-1)/152623)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_11173,h11173,prime_152623,h152623,True.intro⟩

theorem prime_2946683714137 : Nat.Prime 2946683714137 := by
  apply prime_of_checked 2946683714137 5 [2,2,2,3,122778488089] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2946683714137)^((2946683714137-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2946683714137)^((2946683714137-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h122778488089 : (5 : ZMod 2946683714137)^((2946683714137-1)/122778488089)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_122778488089,h122778488089,True.intro⟩

theorem prime_2939 : Nat.Prime 2939 := by
  decide +kernel

theorem prime_70537 : Nat.Prime 70537 := by
  apply prime_of_checked 70537 5 [2,2,2,3,2939] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 70537)^((70537-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 70537)^((70537-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2939 : (5 : ZMod 70537)^((70537-1)/2939)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_2939,h2939,True.intro⟩

theorem prime_17634251 : Nat.Prime 17634251 := by
  apply prime_of_checked 17634251 2 [2,5,5,5,70537] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 17634251)^((17634251-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 17634251)^((17634251-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h70537 : (2 : ZMod 17634251)^((17634251-1)/70537)≠1 := power_ne_one [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_5,h5,prime_70537,h70537,True.intro⟩

theorem prime_2946683342101 : Nat.Prime 2946683342101 := by
  apply prime_of_checked 2946683342101 2 [2,2,3,5,5,557,17634251] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2946683342101)^((2946683342101-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2946683342101)^((2946683342101-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2946683342101)^((2946683342101-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (2 : ZMod 2946683342101)^((2946683342101-1)/557)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17634251 : (2 : ZMod 2946683342101)^((2946683342101-1)/17634251)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_557,h557,prime_17634251,h17634251,True.intro⟩

theorem prime_2179 : Nat.Prime 2179 := by
  decide +kernel

theorem prime_4457293 : Nat.Prime 4457293 := by
  apply prime_of_checked 4457293 14 [2,2,3,7,47,1129] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 4457293)^((4457293-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 4457293)^((4457293-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (14 : ZMod 4457293)^((4457293-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (14 : ZMod 4457293)^((4457293-1)/47)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1129 : (14 : ZMod 4457293)^((4457293-1)/1129)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_47,h47,prime_1129,h1129,True.intro⟩

theorem prime_2913732434101 : Nat.Prime 2913732434101 := by
  apply prime_of_checked 2913732434101 2 [2,2,3,5,5,2179,4457293] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2913732434101)^((2913732434101-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2913732434101)^((2913732434101-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2913732434101)^((2913732434101-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2179 : (2 : ZMod 2913732434101)^((2913732434101-1)/2179)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4457293 : (2 : ZMod 2913732434101)^((2913732434101-1)/4457293)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_2179,h2179,prime_4457293,h4457293,True.intro⟩

theorem prime_4013 : Nat.Prime 4013 := by
  decide +kernel

theorem prime_9807773 : Nat.Prime 9807773 := by
  apply prime_of_checked 9807773 2 [2,2,13,47,4013] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 9807773)^((9807773-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 9807773)^((9807773-1)/13)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 9807773)^((9807773-1)/47)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4013 : (2 : ZMod 9807773)^((9807773-1)/4013)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_47,h47,prime_4013,h4013,True.intro⟩

theorem prime_2913732433933 : Nat.Prime 2913732433933 := by
  apply prime_of_checked 2913732433933 2 [2,2,3,19,1303,9807773] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2913732433933)^((2913732433933-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2913732433933)^((2913732433933-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2913732433933)^((2913732433933-1)/19)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1303 : (2 : ZMod 2913732433933)^((2913732433933-1)/1303)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9807773 : (2 : ZMod 2913732433933)^((2913732433933-1)/9807773)≠1 := power_ne_one [false,false,true,true,true,true,true,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_19,h19,prime_1303,h1303,prime_9807773,h9807773,True.intro⟩

theorem prime_1217 : Nat.Prime 1217 := by
  decide +kernel

theorem prime_302297 : Nat.Prime 302297 := by
  apply prime_of_checked 302297 3 [2,2,2,29,1303] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 302297)^((302297-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 302297)^((302297-1)/29)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1303 : (3 : ZMod 302297)^((302297-1)/1303)≠1 := power_ne_one [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_29,h29,prime_1303,h1303,True.intro⟩

theorem prime_9068911 : Nat.Prime 9068911 := by
  apply prime_of_checked 9068911 6 [2,3,5,302297] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 9068911)^((9068911-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 9068911)^((9068911-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 9068911)^((9068911-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,true,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h302297 : (6 : ZMod 9068911)^((9068911-1)/302297)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_302297,h302297,True.intro⟩

theorem prime_199516043 : Nat.Prime 199516043 := by
  apply prime_of_checked 199516043 2 [2,11,9068911] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 199516043)^((199516043-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 199516043)^((199516043-1)/11)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9068911 : (2 : ZMod 199516043)^((199516043-1)/9068911)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_9068911,h9068911,True.intro⟩

theorem prime_2913732291973 : Nat.Prime 2913732291973 := by
  apply prime_of_checked 2913732291973 5 [2,2,3,1217,199516043] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2913732291973)^((2913732291973-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2913732291973)^((2913732291973-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1217 : (5 : ZMod 2913732291973)^((2913732291973-1)/1217)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199516043 : (5 : ZMod 2913732291973)^((2913732291973-1)/199516043)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1217,h1217,prime_199516043,h199516043,True.intro⟩

theorem prime_1021 : Nat.Prime 1021 := by
  decide +kernel

theorem prime_331 : Nat.Prime 331 := by
  decide +kernel

theorem prime_264139 : Nat.Prime 264139 := by
  apply prime_of_checked 264139 7 [2,3,7,19,331] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 264139)^((264139-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 264139)^((264139-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 264139)^((264139-1)/7)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 264139)^((264139-1)/19)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h331 : (7 : ZMod 264139)^((264139-1)/331)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_19,h19,prime_331,h331,True.intro⟩

theorem prime_2913686668877 : Nat.Prime 2913686668877 := by
  apply prime_of_checked 2913686668877 2 [2,2,37,73,1021,264139] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2913686668877)^((2913686668877-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 2913686668877)^((2913686668877-1)/37)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 2913686668877)^((2913686668877-1)/73)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1021 : (2 : ZMod 2913686668877)^((2913686668877-1)/1021)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h264139 : (2 : ZMod 2913686668877)^((2913686668877-1)/264139)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_37,h37,prime_73,h73,prime_1021,h1021,prime_264139,h264139,True.intro⟩

theorem prime_307 : Nat.Prime 307 := by
  decide +kernel

theorem prime_431 : Nat.Prime 431 := by
  decide +kernel

theorem prime_38791 : Nat.Prime 38791 := by
  apply prime_of_checked 38791 6 [2,3,3,5,431] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 38791)^((38791-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 38791)^((38791-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 38791)^((38791-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (6 : ZMod 38791)^((38791-1)/431)≠1 := power_ne_one [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_431,h431,True.intro⟩

theorem prime_698239 : Nat.Prime 698239 := by
  apply prime_of_checked 698239 3 [2,3,3,38791] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 698239)^((698239-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 698239)^((698239-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h38791 : (3 : ZMod 698239)^((698239-1)/38791)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_38791,h38791,True.intro⟩

theorem prime_1286156239 : Nat.Prime 1286156239 := by
  apply prime_of_checked 1286156239 3 [2,3,307,698239] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1286156239)^((1286156239-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1286156239)^((1286156239-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h307 : (3 : ZMod 1286156239)^((1286156239-1)/307)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h698239 : (3 : ZMod 1286156239)^((1286156239-1)/698239)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_307,h307,prime_698239,h698239,True.intro⟩

theorem prime_2898996162707 : Nat.Prime 2898996162707 := by
  apply prime_of_checked 2898996162707 2 [2,7,7,23,1286156239] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2898996162707)^((2898996162707-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2898996162707)^((2898996162707-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2898996162707)^((2898996162707-1)/23)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1286156239 : (2 : ZMod 2898996162707)^((2898996162707-1)/1286156239)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_23,h23,prime_1286156239,h1286156239,True.intro⟩

theorem prime_12959 : Nat.Prime 12959 := by
  apply prime_of_checked 12959 7 [2,11,19,31] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 12959)^((12959-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 12959)^((12959-1)/11)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 12959)^((12959-1)/19)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 12959)^((12959-1)/31)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_19,h19,prime_31,h31,True.intro⟩

theorem prime_787 : Nat.Prime 787 := by
  decide +kernel

theorem prime_22037 : Nat.Prime 22037 := by
  apply prime_of_checked 22037 2 [2,2,7,787] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 22037)^((22037-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 22037)^((22037-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h787 : (2 : ZMod 22037)^((22037-1)/787)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_787,h787,True.intro⟩

theorem prime_308519 : Nat.Prime 308519 := by
  apply prime_of_checked 308519 14 [2,7,22037] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (14 : ZMod 308519)^((308519-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (14 : ZMod 308519)^((308519-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h22037 : (14 : ZMod 308519)^((308519-1)/22037)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_22037,h22037,True.intro⟩

theorem prime_3702229 : Nat.Prime 3702229 := by
  apply prime_of_checked 3702229 6 [2,2,3,308519] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 3702229)^((3702229-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 3702229)^((3702229-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h308519 : (6 : ZMod 3702229)^((3702229-1)/308519)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_308519,h308519,True.intro⟩

theorem prime_111066871 : Nat.Prime 111066871 := by
  apply prime_of_checked 111066871 3 [2,3,5,3702229] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 111066871)^((111066871-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 111066871)^((111066871-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 111066871)^((111066871-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3702229 : (3 : ZMod 111066871)^((111066871-1)/3702229)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_3702229,h3702229,True.intro⟩

theorem prime_2878631162579 : Nat.Prime 2878631162579 := by
  apply prime_of_checked 2878631162579 2 [2,12959,111066871] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2878631162579)^((2878631162579-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12959 : (2 : ZMod 2878631162579)^((2878631162579-1)/12959)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h111066871 : (2 : ZMod 2878631162579)^((2878631162579-1)/111066871)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_12959,h12959,prime_111066871,h111066871,True.intro⟩

theorem prime_3407 : Nat.Prime 3407 := by
  decide +kernel

theorem prime_20443 : Nat.Prime 20443 := by
  apply prime_of_checked 20443 2 [2,3,3407] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 20443)^((20443-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 20443)^((20443-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3407 : (2 : ZMod 20443)^((20443-1)/3407)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3407,h3407,True.intro⟩

theorem prime_291491 : Nat.Prime 291491 := by
  apply prime_of_checked 291491 2 [2,5,103,283] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 291491)^((291491-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 291491)^((291491-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 291491)^((291491-1)/103)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (2 : ZMod 291491)^((291491-1)/283)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_103,h103,prime_283,h283,True.intro⟩

end A154258.FourthWindowPrimes
