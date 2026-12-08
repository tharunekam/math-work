import KernelPratt
import FourthPratt001
import FourthPratt049
import FourthPratt006
import FourthPratt026
import FourthPratt010
import FourthPratt011
import FourthPratt005
import FourthPratt003
import FourthPratt021
import FourthPratt017
import FourthPratt002
import FourthPratt013
import FourthPratt038
import FourthPratt042

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_3032089 : Nat.Prime 3032089 := by
  apply prime_of_checked 3032089 13 [2,2,2,3,126337] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 3032089)^((3032089-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 3032089)^((3032089-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h126337 : (13 : ZMod 3032089)^((3032089-1)/126337)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_126337,h126337,True.intro⟩

theorem prime_2998165988269 : Nat.Prime 2998165988269 := by
  apply prime_of_checked 2998165988269 2 [2,2,3,3,11,11,227,3032089] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998165988269)^((2998165988269-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2998165988269)^((2998165988269-1)/3)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2998165988269)^((2998165988269-1)/11)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (2 : ZMod 2998165988269)^((2998165988269-1)/227)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3032089 : (2 : ZMod 2998165988269)^((2998165988269-1)/3032089)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_11,h11,prime_227,h227,prime_3032089,h3032089,True.intro⟩

theorem prime_1523 : Nat.Prime 1523 := by
  decide +kernel

theorem prime_73019 : Nat.Prime 73019 := by
  apply prime_of_checked 73019 2 [2,11,3319] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 73019)^((73019-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 73019)^((73019-1)/11)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3319 : (2 : ZMod 73019)^((73019-1)/3319)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_3319,h3319,True.intro⟩

theorem prime_444831749 : Nat.Prime 444831749 := by
  apply prime_of_checked 444831749 2 [2,2,1523,73019] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 444831749)^((444831749-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1523 : (2 : ZMod 444831749)^((444831749-1)/1523)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73019 : (2 : ZMod 444831749)^((444831749-1)/73019)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_1523,h1523,prime_73019,h73019,True.intro⟩

theorem prime_2998165988261 : Nat.Prime 2998165988261 := by
  apply prime_of_checked 2998165988261 2 [2,2,5,337,444831749] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998165988261)^((2998165988261-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2998165988261)^((2998165988261-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (2 : ZMod 2998165988261)^((2998165988261-1)/337)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h444831749 : (2 : ZMod 2998165988261)^((2998165988261-1)/444831749)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_337,h337,prime_444831749,h444831749,True.intro⟩

theorem prime_102653 : Nat.Prime 102653 := by
  apply prime_of_checked 102653 2 [2,2,11,2333] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 102653)^((102653-1)/2)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 102653)^((102653-1)/11)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2333 : (2 : ZMod 102653)^((102653-1)/2333)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_2333,h2333,True.intro⟩

theorem prime_8622853 : Nat.Prime 8622853 := by
  apply prime_of_checked 8622853 2 [2,2,3,7,102653] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 8622853)^((8622853-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8622853)^((8622853-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 8622853)^((8622853-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h102653 : (2 : ZMod 8622853)^((8622853-1)/102653)≠1 := power_ne_one [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_102653,h102653,True.intro⟩

theorem prime_2998165988101 : Nat.Prime 2998165988101 := by
  apply prime_of_checked 2998165988101 2 [2,2,3,5,5,19,61,8622853] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998165988101)^((2998165988101-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2998165988101)^((2998165988101-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2998165988101)^((2998165988101-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2998165988101)^((2998165988101-1)/19)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 2998165988101)^((2998165988101-1)/61)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,false,true,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8622853 : (2 : ZMod 2998165988101)^((2998165988101-1)/8622853)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_19,h19,prime_61,h61,prime_8622853,h8622853,True.intro⟩

theorem prime_53951 : Nat.Prime 53951 := by
  apply prime_of_checked 53951 7 [2,5,5,13,83] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 53951)^((53951-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 53951)^((53951-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 53951)^((53951-1)/13)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (7 : ZMod 53951)^((53951-1)/83)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_13,h13,prime_83,h83,True.intro⟩

theorem prime_71215321 : Nat.Prime 71215321 := by
  apply prime_of_checked 71215321 19 [2,2,2,3,5,11,53951] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (19 : ZMod 71215321)^((71215321-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 71215321)^((71215321-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (19 : ZMod 71215321)^((71215321-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (19 : ZMod 71215321)^((71215321-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53951 : (19 : ZMod 71215321)^((71215321-1)/53951)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_11,h11,prime_53951,h53951,True.intro⟩

theorem prime_2998165014101 : Nat.Prime 2998165014101 := by
  apply prime_of_checked 2998165014101 2 [2,2,5,5,421,71215321] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998165014101)^((2998165014101-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2998165014101)^((2998165014101-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (2 : ZMod 2998165014101)^((2998165014101-1)/421)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71215321 : (2 : ZMod 2998165014101)^((2998165014101-1)/71215321)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_421,h421,prime_71215321,h71215321,True.intro⟩

theorem prime_2677 : Nat.Prime 2677 := by
  decide +kernel

theorem prime_14249 : Nat.Prime 14249 := by
  apply prime_of_checked 14249 3 [2,2,2,13,137] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 14249)^((14249-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 14249)^((14249-1)/13)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 14249)^((14249-1)/137)≠1 := power_ne_one [false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_13,h13,prime_137,h137,True.intro⟩

theorem prime_49969390631 : Nat.Prime 49969390631 := by
  apply prime_of_checked 49969390631 23 [2,5,131,2677,14249] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (23 : ZMod 49969390631)^((49969390631-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (23 : ZMod 49969390631)^((49969390631-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (23 : ZMod 49969390631)^((49969390631-1)/131)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2677 : (23 : ZMod 49969390631)^((49969390631-1)/2677)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h14249 : (23 : ZMod 49969390631)^((49969390631-1)/14249)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_131,h131,prime_2677,h2677,prime_14249,h14249,True.intro⟩

theorem prime_2998163437861 : Nat.Prime 2998163437861 := by
  apply prime_of_checked 2998163437861 10 [2,2,3,5,49969390631] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2998163437861)^((2998163437861-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2998163437861)^((2998163437861-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 2998163437861)^((2998163437861-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h49969390631 : (10 : ZMod 2998163437861)^((2998163437861-1)/49969390631)≠1 := power_ne_one [false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_49969390631,h49969390631,True.intro⟩

theorem prime_22699 : Nat.Prime 22699 := by
  apply prime_of_checked 22699 12 [2,3,3,13,97] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (12 : ZMod 22699)^((22699-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 22699)^((22699-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (12 : ZMod 22699)^((22699-1)/13)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (12 : ZMod 22699)^((22699-1)/97)≠1 := power_ne_one [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_97,h97,True.intro⟩

theorem prime_84394883 : Nat.Prime 84394883 := by
  apply prime_of_checked 84394883 2 [2,11,13,13,22699] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 84394883)^((84394883-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 84394883)^((84394883-1)/11)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 84394883)^((84394883-1)/13)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h22699 : (2 : ZMod 84394883)^((84394883-1)/22699)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_13,h13,prime_13,h13,prime_22699,h22699,True.intro⟩

theorem prime_1498515542549 : Nat.Prime 1498515542549 := by
  apply prime_of_checked 1498515542549 2 [2,2,23,193,84394883] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1498515542549)^((1498515542549-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 1498515542549)^((1498515542549-1)/23)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (2 : ZMod 1498515542549)^((1498515542549-1)/193)≠1 := power_ne_one [false,false,true,false,true,false,false,false,true,true,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h84394883 : (2 : ZMod 1498515542549)^((1498515542549-1)/84394883)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_23,h23,prime_193,h193,prime_84394883,h84394883,True.intro⟩

theorem prime_2997031085099 : Nat.Prime 2997031085099 := by
  apply prime_of_checked 2997031085099 2 [2,1498515542549] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2997031085099)^((2997031085099-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1498515542549 : (2 : ZMod 2997031085099)^((2997031085099-1)/1498515542549)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1498515542549,h1498515542549,True.intro⟩

theorem prime_4408951 : Nat.Prime 4408951 := by
  apply prime_of_checked 4408951 3 [2,3,5,5,7,13,17,19] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 4408951)^((4408951-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4408951)^((4408951-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 4408951)^((4408951-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 4408951)^((4408951-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 4408951)^((4408951-1)/13)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 4408951)^((4408951-1)/17)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 4408951)^((4408951-1)/19)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_5,h5,prime_7,h7,prime_13,h13,prime_17,h17,prime_19,h19,True.intro⟩

theorem prime_1022876633 : Nat.Prime 1022876633 := by
  apply prime_of_checked 1022876633 3 [2,2,2,29,4408951] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1022876633)^((1022876633-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 1022876633)^((1022876633-1)/29)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4408951 : (3 : ZMod 1022876633)^((1022876633-1)/4408951)≠1 := power_ne_one [false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_29,h29,prime_4408951,h4408951,True.intro⟩

theorem prime_2997028534691 : Nat.Prime 2997028534691 := by
  apply prime_of_checked 2997028534691 2 [2,5,293,1022876633] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2997028534691)^((2997028534691-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2997028534691)^((2997028534691-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h293 : (2 : ZMod 2997028534691)^((2997028534691-1)/293)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1022876633 : (2 : ZMod 2997028534691)^((2997028534691-1)/1022876633)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_293,h293,prime_1022876633,h1022876633,True.intro⟩

theorem prime_278843 : Nat.Prime 278843 := by
  apply prime_of_checked 278843 2 [2,107,1303] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 278843)^((278843-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 278843)^((278843-1)/107)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1303 : (2 : ZMod 278843)^((278843-1)/1303)≠1 := power_ne_one [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_107,h107,prime_1303,h1303,True.intro⟩

theorem prime_2996209861451 : Nat.Prime 2996209861451 := by
  apply prime_of_checked 2996209861451 2 [2,5,5,13,61,271,278843] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2996209861451)^((2996209861451-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2996209861451)^((2996209861451-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2996209861451)^((2996209861451-1)/13)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 2996209861451)^((2996209861451-1)/61)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,false,true,false,true,false,false,false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (2 : ZMod 2996209861451)^((2996209861451-1)/271)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,true,false,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h278843 : (2 : ZMod 2996209861451)^((2996209861451-1)/278843)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_13,h13,prime_61,h61,prime_271,h271,prime_278843,h278843,True.intro⟩

theorem prime_3229 : Nat.Prime 3229 := by
  decide +kernel

theorem prime_193841 : Nat.Prime 193841 := by
  apply prime_of_checked 193841 11 [2,2,2,2,5,2423] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 193841)^((193841-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 193841)^((193841-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2423 : (11 : ZMod 193841)^((193841-1)/2423)≠1 := power_ne_one [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_2423,h2423,True.intro⟩

theorem prime_387683 : Nat.Prime 387683 := by
  apply prime_of_checked 387683 2 [2,193841] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 387683)^((387683-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h193841 : (2 : ZMod 387683)^((387683-1)/193841)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_193841,h193841,True.intro⟩

theorem prime_1497186774773 : Nat.Prime 1497186774773 := by
  apply prime_of_checked 1497186774773 2 [2,2,13,23,3229,387683] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1497186774773)^((1497186774773-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 1497186774773)^((1497186774773-1)/13)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 1497186774773)^((1497186774773-1)/23)≠1 := power_ne_one [false,false,true,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3229 : (2 : ZMod 1497186774773)^((1497186774773-1)/3229)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h387683 : (2 : ZMod 1497186774773)^((1497186774773-1)/387683)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_23,h23,prime_3229,h3229,prime_387683,h387683,True.intro⟩

theorem prime_2994373549547 : Nat.Prime 2994373549547 := by
  apply prime_of_checked 2994373549547 2 [2,1497186774773] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994373549547)^((2994373549547-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1497186774773 : (2 : ZMod 2994373549547)^((2994373549547-1)/1497186774773)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1497186774773,h1497186774773,True.intro⟩

end A154258.FourthWindowPrimes
