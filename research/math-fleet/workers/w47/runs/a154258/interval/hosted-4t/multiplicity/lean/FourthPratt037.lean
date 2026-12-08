import KernelPratt
import FourthPratt001
import FourthPratt003
import FourthPratt036
import FourthPratt017
import FourthPratt034
import FourthPratt006
import FourthPratt029
import FourthPratt014
import FourthPratt008
import FourthPratt022
import FourthPratt005
import FourthPratt007
import FourthPratt033

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_1869419 : Nat.Prime 1869419 := by
  apply prime_of_checked 1869419 2 [2,257,3637] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1869419)^((1869419-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h257 : (2 : ZMod 1869419)^((1869419-1)/257)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3637 : (2 : ZMod 1869419)^((1869419-1)/3637)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_257,h257,prime_3637,h3637,True.intro⟩

theorem prime_2997852652133 : Nat.Prime 2997852652133 := by
  apply prime_of_checked 2997852652133 2 [2,2,13,30839,1869419] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2997852652133)^((2997852652133-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2997852652133)^((2997852652133-1)/13)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h30839 : (2 : ZMod 2997852652133)^((2997852652133-1)/30839)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1869419 : (2 : ZMod 2997852652133)^((2997852652133-1)/1869419)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_30839,h30839,prime_1869419,h1869419,True.intro⟩

theorem prime_8941 : Nat.Prime 8941 := by
  decide +kernel

theorem prime_9157 : Nat.Prime 9157 := by
  decide +kernel

theorem prime_2997852137993 : Nat.Prime 2997852137993 := by
  apply prime_of_checked 2997852137993 3 [2,2,2,23,199,8941,9157] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2997852137993)^((2997852137993-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 2997852137993)^((2997852137993-1)/23)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (3 : ZMod 2997852137993)^((2997852137993-1)/199)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8941 : (3 : ZMod 2997852137993)^((2997852137993-1)/8941)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9157 : (3 : ZMod 2997852137993)^((2997852137993-1)/9157)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_23,h23,prime_199,h199,prime_8941,h8941,prime_9157,h9157,True.intro⟩

theorem prime_2347 : Nat.Prime 2347 := by
  decide +kernel

theorem prime_5693 : Nat.Prime 5693 := by
  decide +kernel

theorem prime_80168827 : Nat.Prime 80168827 := by
  apply prime_of_checked 80168827 2 [2,3,2347,5693] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 80168827)^((80168827-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 80168827)^((80168827-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2347 : (2 : ZMod 80168827)^((80168827-1)/2347)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5693 : (2 : ZMod 80168827)^((80168827-1)/5693)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_2347,h2347,prime_5693,h5693,True.intro⟩

theorem prime_2997031428569 : Nat.Prime 2997031428569 := by
  apply prime_of_checked 2997031428569 3 [2,2,2,4673,80168827] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2997031428569)^((2997031428569-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4673 : (3 : ZMod 2997031428569)^((2997031428569-1)/4673)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h80168827 : (3 : ZMod 2997031428569)^((2997031428569-1)/80168827)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_4673,h4673,prime_80168827,h80168827,True.intro⟩

theorem prime_9293 : Nat.Prime 9293 := by
  decide +kernel

theorem prime_18587 : Nat.Prime 18587 := by
  apply prime_of_checked 18587 2 [2,9293] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18587)^((18587-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9293 : (2 : ZMod 18587)^((18587-1)/9293)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_9293,h9293,True.intro⟩

theorem prime_1040873 : Nat.Prime 1040873 := by
  apply prime_of_checked 1040873 3 [2,2,2,7,18587] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1040873)^((1040873-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1040873)^((1040873-1)/7)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18587 : (3 : ZMod 1040873)^((1040873-1)/18587)≠1 := power_ne_one [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_18587,h18587,True.intro⟩

theorem prime_28817609879 : Nat.Prime 28817609879 := by
  apply prime_of_checked 28817609879 7 [2,109,127,1040873] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 28817609879)^((28817609879-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (7 : ZMod 28817609879)^((28817609879-1)/109)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (7 : ZMod 28817609879)^((28817609879-1)/127)≠1 := power_ne_one [false,true,false,true,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1040873 : (7 : ZMod 28817609879)^((28817609879-1)/1040873)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_109,h109,prime_127,h127,prime_1040873,h1040873,True.intro⟩

theorem prime_2997031427417 : Nat.Prime 2997031427417 := by
  apply prime_of_checked 2997031427417 3 [2,2,2,13,28817609879] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2997031427417)^((2997031427417-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2997031427417)^((2997031427417-1)/13)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h28817609879 : (3 : ZMod 2997031427417)^((2997031427417-1)/28817609879)≠1 := power_ne_one [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_28817609879,h28817609879,True.intro⟩

theorem prime_2503 : Nat.Prime 2503 := by
  decide +kernel

theorem prime_9619 : Nat.Prime 9619 := by
  decide +kernel

theorem prime_2995195116229 : Nat.Prime 2995195116229 := by
  apply prime_of_checked 2995195116229 2 [2,2,3,7,1481,2503,9619] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2995195116229)^((2995195116229-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2995195116229)^((2995195116229-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2995195116229)^((2995195116229-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1481 : (2 : ZMod 2995195116229)^((2995195116229-1)/1481)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,true,true,true,false,true,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2503 : (2 : ZMod 2995195116229)^((2995195116229-1)/2503)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9619 : (2 : ZMod 2995195116229)^((2995195116229-1)/9619)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_1481,h1481,prime_2503,h2503,prime_9619,h9619,True.intro⟩

theorem prime_1153 : Nat.Prime 1153 := by
  decide +kernel

theorem prime_13133218829 : Nat.Prime 13133218829 := by
  apply prime_of_checked 13133218829 2 [2,2,17,191,877,1153] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 13133218829)^((13133218829-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 13133218829)^((13133218829-1)/17)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 13133218829)^((13133218829-1)/191)≠1 := power_ne_one [false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h877 : (2 : ZMod 13133218829)^((13133218829-1)/877)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1153 : (2 : ZMod 13133218829)^((13133218829-1)/1153)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_17,h17,prime_191,h191,prime_877,h877,prime_1153,h1153,True.intro⟩

theorem prime_2994373893013 : Nat.Prime 2994373893013 := by
  apply prime_of_checked 2994373893013 2 [2,2,3,19,13133218829] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994373893013)^((2994373893013-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2994373893013)^((2994373893013-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2994373893013)^((2994373893013-1)/19)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13133218829 : (2 : ZMod 2994373893013)^((2994373893013-1)/13133218829)≠1 := power_ne_one [false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_19,h19,prime_13133218829,h13133218829,True.intro⟩

theorem prime_234007 : Nat.Prime 234007 := by
  apply prime_of_checked 234007 7 [2,3,43,907] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 234007)^((234007-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 234007)^((234007-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (7 : ZMod 234007)^((234007-1)/43)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h907 : (7 : ZMod 234007)^((234007-1)/907)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_43,h43,prime_907,h907,True.intro⟩

theorem prime_2994373696603 : Nat.Prime 2994373696603 := by
  apply prime_of_checked 2994373696603 2 [2,3,1129,1889,234007] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994373696603)^((2994373696603-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2994373696603)^((2994373696603-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1129 : (2 : ZMod 2994373696603)^((2994373696603-1)/1129)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1889 : (2 : ZMod 2994373696603)^((2994373696603-1)/1889)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h234007 : (2 : ZMod 2994373696603)^((2994373696603-1)/234007)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1129,h1129,prime_1889,h1889,prime_234007,h234007,True.intro⟩

theorem prime_977 : Nat.Prime 977 := by
  decide +kernel

theorem prime_2510254951 : Nat.Prime 2510254951 := by
  apply prime_of_checked 2510254951 3 [2,3,5,5,7,977,2447] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2510254951)^((2510254951-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2510254951)^((2510254951-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2510254951)^((2510254951-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2510254951)^((2510254951-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h977 : (3 : ZMod 2510254951)^((2510254951-1)/977)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2447 : (3 : ZMod 2510254951)^((2510254951-1)/2447)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_7,h7,prime_977,h977,prime_2447,h2447,True.intro⟩

theorem prime_2992223901593 : Nat.Prime 2992223901593 := by
  apply prime_of_checked 2992223901593 3 [2,2,2,149,2510254951] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2992223901593)^((2992223901593-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h149 : (3 : ZMod 2992223901593)^((2992223901593-1)/149)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2510254951 : (3 : ZMod 2992223901593)^((2992223901593-1)/2510254951)≠1 := power_ne_one [false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_149,h149,prime_2510254951,h2510254951,True.intro⟩

theorem prime_8353 : Nat.Prime 8353 := by
  decide +kernel

theorem prime_3959323 : Nat.Prime 3959323 := by
  apply prime_of_checked 3959323 2 [2,3,79,8353] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3959323)^((3959323-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3959323)^((3959323-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 3959323)^((3959323-1)/79)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h8353 : (2 : ZMod 3959323)^((3959323-1)/8353)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_79,h79,prime_8353,h8353,True.intro⟩

theorem prime_15837293 : Nat.Prime 15837293 := by
  apply prime_of_checked 15837293 2 [2,2,3959323] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 15837293)^((15837293-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3959323 : (2 : ZMod 15837293)^((15837293-1)/3959323)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3959323,h3959323,True.intro⟩

theorem prime_1615403887 : Nat.Prime 1615403887 := by
  apply prime_of_checked 1615403887 3 [2,3,17,15837293] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1615403887)^((1615403887-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1615403887)^((1615403887-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 1615403887)^((1615403887-1)/17)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15837293 : (3 : ZMod 1615403887)^((1615403887-1)/15837293)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_15837293,h15837293,True.intro⟩

theorem prime_248772198599 : Nat.Prime 248772198599 := by
  apply prime_of_checked 248772198599 7 [2,7,11,1615403887] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 248772198599)^((248772198599-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 248772198599)^((248772198599-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,true,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 248772198599)^((248772198599-1)/11)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1615403887 : (7 : ZMod 248772198599)^((248772198599-1)/1615403887)≠1 := power_ne_one [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_11,h11,prime_1615403887,h1615403887,True.intro⟩

theorem prime_2985266383189 : Nat.Prime 2985266383189 := by
  apply prime_of_checked 2985266383189 2 [2,2,3,248772198599] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2985266383189)^((2985266383189-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2985266383189)^((2985266383189-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h248772198599 : (2 : ZMod 2985266383189)^((2985266383189-1)/248772198599)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_248772198599,h248772198599,True.intro⟩

theorem prime_2459 : Nat.Prime 2459 := by
  decide +kernel

theorem prime_1701629 : Nat.Prime 1701629 := by
  apply prime_of_checked 1701629 2 [2,2,173,2459] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1701629)^((1701629-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 1701629)^((1701629-1)/173)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2459 : (2 : ZMod 1701629)^((1701629-1)/2459)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_173,h173,prime_2459,h2459,True.intro⟩

theorem prime_3403259 : Nat.Prime 3403259 := by
  apply prime_of_checked 3403259 2 [2,1701629] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3403259)^((3403259-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1701629 : (2 : ZMod 3403259)^((3403259-1)/1701629)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1701629,h1701629,True.intro⟩

theorem prime_2984998468901 : Nat.Prime 2984998468901 := by
  apply prime_of_checked 2984998468901 3 [2,2,5,5,7,7,179,3403259] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2984998468901)^((2984998468901-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2984998468901)^((2984998468901-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2984998468901)^((2984998468901-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h179 : (3 : ZMod 2984998468901)^((2984998468901-1)/179)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3403259 : (3 : ZMod 2984998468901)^((2984998468901-1)/3403259)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_7,h7,prime_7,h7,prime_179,h179,prime_3403259,h3403259,True.intro⟩

theorem prime_5849 : Nat.Prime 5849 := by
  decide +kernel

theorem prime_11699 : Nat.Prime 11699 := by
  apply prime_of_checked 11699 2 [2,5849] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11699)^((11699-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5849 : (2 : ZMod 11699)^((11699-1)/5849)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5849,h5849,True.intro⟩

theorem prime_75377 : Nat.Prime 75377 := by
  apply prime_of_checked 75377 3 [2,2,2,2,7,673] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 75377)^((75377-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 75377)^((75377-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h673 : (3 : ZMod 75377)^((75377-1)/673)≠1 := power_ne_one [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_673,h673,True.intro⟩

theorem prime_42512629 : Nat.Prime 42512629 := by
  apply prime_of_checked 42512629 2 [2,2,3,47,75377] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 42512629)^((42512629-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 42512629)^((42512629-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 42512629)^((42512629-1)/47)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h75377 : (2 : ZMod 42512629)^((42512629-1)/75377)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_47,h47,prime_75377,h75377,True.intro⟩

end A154258.FourthWindowPrimes
