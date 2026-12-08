import KernelPratt
import FourthPratt001
import FourthPratt005
import FourthPratt033
import FourthPratt014
import FourthPratt003
import FourthPratt008
import FourthPratt026
import FourthPratt010
import FourthPratt015
import FourthPratt006
import FourthPratt022
import FourthPratt002
import FourthPratt012

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999985151939 : Nat.Prime 2999985151939 := by
  apply prime_of_checked 2999985151939 2 [2,3,61,8196680743] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999985151939)^((2999985151939-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999985151939)^((2999985151939-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 2999985151939)^((2999985151939-1)/61)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8196680743 : (2 : ZMod 2999985151939)^((2999985151939-1)/8196680743)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_61,h61,prime_8196680743,h8196680743,True.intro⟩

theorem prime_13921 : Nat.Prime 13921 := by
  apply prime_of_checked 13921 7 [2,2,2,2,2,3,5,29] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 13921)^((13921-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 13921)^((13921-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 13921)^((13921-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 13921)^((13921-1)/29)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_29,h29,True.intro⟩

theorem prime_21379 : Nat.Prime 21379 := by
  apply prime_of_checked 21379 2 [2,3,7,509] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 21379)^((21379-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 21379)^((21379-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 21379)^((21379-1)/7)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h509 : (2 : ZMod 21379)^((21379-1)/509)≠1 := power_ne_one [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_509,h509,True.intro⟩

theorem prime_598613 : Nat.Prime 598613 := by
  apply prime_of_checked 598613 3 [2,2,7,21379] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 598613)^((598613-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 598613)^((598613-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21379 : (3 : ZMod 598613)^((598613-1)/21379)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_21379,h21379,True.intro⟩

theorem prime_16666583147 : Nat.Prime 16666583147 := by
  apply prime_of_checked 16666583147 2 [2,13921,598613] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 16666583147)^((16666583147-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13921 : (2 : ZMod 16666583147)^((16666583147-1)/13921)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h598613 : (2 : ZMod 16666583147)^((16666583147-1)/598613)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_13921,h13921,prime_598613,h598613,True.intro⟩

theorem prime_499997494411 : Nat.Prime 499997494411 := by
  apply prime_of_checked 499997494411 2 [2,3,5,16666583147] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 499997494411)^((499997494411-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 499997494411)^((499997494411-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 499997494411)^((499997494411-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h16666583147 : (2 : ZMod 499997494411)^((499997494411-1)/16666583147)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_16666583147,h16666583147,True.intro⟩

theorem prime_2999984966467 : Nat.Prime 2999984966467 := by
  apply prime_of_checked 2999984966467 2 [2,3,499997494411] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999984966467)^((2999984966467-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999984966467)^((2999984966467-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h499997494411 : (2 : ZMod 2999984966467)^((2999984966467-1)/499997494411)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_499997494411,h499997494411,True.intro⟩

theorem prime_81131 : Nat.Prime 81131 := by
  apply prime_of_checked 81131 2 [2,5,7,19,61] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 81131)^((81131-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 81131)^((81131-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 81131)^((81131-1)/7)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 81131)^((81131-1)/19)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 81131)^((81131-1)/61)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_19,h19,prime_61,h61,True.intro⟩

theorem prime_1328601257 : Nat.Prime 1328601257 := by
  apply prime_of_checked 1328601257 3 [2,2,2,23,89,81131] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1328601257)^((1328601257-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 1328601257)^((1328601257-1)/23)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 1328601257)^((1328601257-1)/89)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h81131 : (3 : ZMod 1328601257)^((1328601257-1)/81131)≠1 := power_ne_one [false,false,false,true,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_23,h23,prime_89,h89,prime_81131,h81131,True.intro⟩

theorem prime_2999981638307 : Nat.Prime 2999981638307 := by
  apply prime_of_checked 2999981638307 2 [2,1129,1328601257] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999981638307)^((2999981638307-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1129 : (2 : ZMod 2999981638307)^((2999981638307-1)/1129)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1328601257 : (2 : ZMod 2999981638307)^((2999981638307-1)/1328601257)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1129,h1129,prime_1328601257,h1328601257,True.intro⟩

theorem prime_8627 : Nat.Prime 8627 := by
  decide +kernel

theorem prime_1552861 : Nat.Prime 1552861 := by
  apply prime_of_checked 1552861 6 [2,2,3,3,5,8627] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 1552861)^((1552861-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1552861)^((1552861-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1552861)^((1552861-1)/5)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8627 : (6 : ZMod 1552861)^((1552861-1)/8627)≠1 := power_ne_one [false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_8627,h8627,True.intro⟩

theorem prime_27951499 : Nat.Prime 27951499 := by
  apply prime_of_checked 27951499 3 [2,3,3,1552861] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 27951499)^((27951499-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 27951499)^((27951499-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1552861 : (3 : ZMod 27951499)^((27951499-1)/1552861)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_1552861,h1552861,True.intro⟩

theorem prime_2999978484673 : Nat.Prime 2999978484673 := by
  apply prime_of_checked 2999978484673 10 [2,2,2,2,2,2,3,13,43,27951499] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2999978484673)^((2999978484673-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2999978484673)^((2999978484673-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 2999978484673)^((2999978484673-1)/13)≠1 := power_ne_one [false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (10 : ZMod 2999978484673)^((2999978484673-1)/43)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h27951499 : (10 : ZMod 2999978484673)^((2999978484673-1)/27951499)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_43,h43,prime_27951499,h27951499,True.intro⟩

theorem prime_71593 : Nat.Prime 71593 := by
  apply prime_of_checked 71593 5 [2,2,2,3,19,157] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 71593)^((71593-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 71593)^((71593-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 71593)^((71593-1)/19)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (5 : ZMod 71593)^((71593-1)/157)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_19,h19,prime_157,h157,True.intro⟩

theorem prime_119273939 : Nat.Prime 119273939 := by
  apply prime_of_checked 119273939 2 [2,7,7,17,71593] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 119273939)^((119273939-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 119273939)^((119273939-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 119273939)^((119273939-1)/17)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71593 : (2 : ZMod 119273939)^((119273939-1)/71593)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_17,h17,prime_71593,h71593,True.intro⟩

theorem prime_2999978113729 : Nat.Prime 2999978113729 := by
  apply prime_of_checked 2999978113729 29 [2,2,2,2,2,2,3,131,119273939] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (29 : ZMod 2999978113729)^((2999978113729-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (29 : ZMod 2999978113729)^((2999978113729-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h131 : (29 : ZMod 2999978113729)^((2999978113729-1)/131)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h119273939 : (29 : ZMod 2999978113729)^((2999978113729-1)/119273939)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_131,h131,prime_119273939,h119273939,True.intro⟩

theorem prime_4253 : Nat.Prime 4253 := by
  decide +kernel

theorem prime_187133 : Nat.Prime 187133 := by
  apply prime_of_checked 187133 3 [2,2,11,4253] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 187133)^((187133-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 187133)^((187133-1)/11)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4253 : (3 : ZMod 187133)^((187133-1)/4253)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_4253,h4253,True.intro⟩

theorem prime_2999963555473 : Nat.Prime 2999963555473 := by
  apply prime_of_checked 2999963555473 7 [2,2,2,2,3,13,23,1117,187133] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999963555473)^((2999963555473-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2999963555473)^((2999963555473-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 2999963555473)^((2999963555473-1)/13)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 2999963555473)^((2999963555473-1)/23)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1117 : (7 : ZMod 2999963555473)^((2999963555473-1)/1117)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h187133 : (7 : ZMod 2999963555473)^((2999963555473-1)/187133)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_23,h23,prime_1117,h1117,prime_187133,h187133,True.intro⟩

theorem prime_3917 : Nat.Prime 3917 := by
  decide +kernel

theorem prime_15643 : Nat.Prime 15643 := by
  apply prime_of_checked 15643 5 [2,3,3,11,79] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 15643)^((15643-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 15643)^((15643-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 15643)^((15643-1)/11)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (5 : ZMod 15643)^((15643-1)/79)≠1 := power_ne_one [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_79,h79,True.intro⟩

theorem prime_531863 : Nat.Prime 531863 := by
  apply prime_of_checked 531863 5 [2,17,15643] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 531863)^((531863-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 531863)^((531863-1)/17)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15643 : (5 : ZMod 531863)^((531863-1)/15643)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_15643,h15643,True.intro⟩

theorem prime_3191179 : Nat.Prime 3191179 := by
  apply prime_of_checked 3191179 10 [2,3,531863] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 3191179)^((3191179-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 3191179)^((3191179-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h531863 : (10 : ZMod 3191179)^((3191179-1)/531863)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_531863,h531863,True.intro⟩

theorem prime_2999963554321 : Nat.Prime 2999963554321 := by
  apply prime_of_checked 2999963554321 13 [2,2,2,2,3,5,3917,3191179] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2999963554321)^((2999963554321-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2999963554321)^((2999963554321-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 2999963554321)^((2999963554321-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3917 : (13 : ZMod 2999963554321)^((2999963554321-1)/3917)≠1 := power_ne_one [false,false,false,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3191179 : (13 : ZMod 2999963554321)^((2999963554321-1)/3191179)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_3917,h3917,prime_3191179,h3191179,True.intro⟩

theorem prime_9643 : Nat.Prime 9643 := by
  decide +kernel

theorem prime_519024833 : Nat.Prime 519024833 := by
  apply prime_of_checked 519024833 3 [2,2,2,2,2,2,29,29,9643] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 519024833)^((519024833-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 519024833)^((519024833-1)/29)≠1 := power_ne_one [false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9643 : (3 : ZMod 519024833)^((519024833-1)/9643)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_29,h29,prime_29,h29,prime_9643,h9643,True.intro⟩

theorem prime_2999963534741 : Nat.Prime 2999963534741 := by
  apply prime_of_checked 2999963534741 2 [2,2,5,17,17,519024833] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999963534741)^((2999963534741-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999963534741)^((2999963534741-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2999963534741)^((2999963534741-1)/17)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h519024833 : (2 : ZMod 2999963534741)^((2999963534741-1)/519024833)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_17,h17,prime_17,h17,prime_519024833,h519024833,True.intro⟩

theorem prime_327583 : Nat.Prime 327583 := by
  apply prime_of_checked 327583 3 [2,3,3,18199] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 327583)^((327583-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 327583)^((327583-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h18199 : (3 : ZMod 327583)^((327583-1)/18199)≠1 := power_ne_one [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_18199,h18199,True.intro⟩

theorem prime_2999963183377 : Nat.Prime 2999963183377 := by
  apply prime_of_checked 2999963183377 7 [2,2,2,2,3,101,1889,327583] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999963183377)^((2999963183377-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2999963183377)^((2999963183377-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (7 : ZMod 2999963183377)^((2999963183377-1)/101)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1889 : (7 : ZMod 2999963183377)^((2999963183377-1)/1889)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h327583 : (7 : ZMod 2999963183377)^((2999963183377-1)/327583)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_101,h101,prime_1889,h1889,prime_327583,h327583,True.intro⟩

theorem prime_4967 : Nat.Prime 4967 := by
  decide +kernel

theorem prime_41357 : Nat.Prime 41357 := by
  apply prime_of_checked 41357 2 [2,2,7,7,211] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 41357)^((41357-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 41357)^((41357-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (2 : ZMod 41357)^((41357-1)/211)≠1 := power_ne_one [false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_7,h7,prime_211,h211,True.intro⟩

theorem prime_2999956878277 : Nat.Prime 2999956878277 := by
  apply prime_of_checked 2999956878277 5 [2,2,3,1217,4967,41357] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999956878277)^((2999956878277-1)/2)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999956878277)^((2999956878277-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1217 : (5 : ZMod 2999956878277)^((2999956878277-1)/1217)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4967 : (5 : ZMod 2999956878277)^((2999956878277-1)/4967)≠1 := power_ne_one [false,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41357 : (5 : ZMod 2999956878277)^((2999956878277-1)/41357)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_1217,h1217,prime_4967,h4967,prime_41357,h41357,True.intro⟩

theorem prime_4673 : Nat.Prime 4673 := by
  decide +kernel

theorem prime_727 : Nat.Prime 727 := by
  decide +kernel

end A154258.FourthWindowPrimes
