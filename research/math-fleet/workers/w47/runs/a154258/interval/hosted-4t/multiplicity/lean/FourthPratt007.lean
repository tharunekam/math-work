import KernelPratt
import FourthPratt001
import FourthPratt005
import FourthPratt006
import FourthPratt002
import FourthPratt003
import FourthPratt004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999975826821 : Nat.Prime 2999975826821 := by
  apply prime_of_checked 2999975826821 2 [2,2,5,7,107,200265409] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999975826821)^((2999975826821-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999975826821)^((2999975826821-1)/5)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999975826821)^((2999975826821-1)/7)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 2999975826821)^((2999975826821-1)/107)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h200265409 : (2 : ZMod 2999975826821)^((2999975826821-1)/200265409)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_7,h7,prime_107,h107,prime_200265409,h200265409,True.intro⟩

theorem prime_4703 : Nat.Prime 4703 := by
  decide +kernel

theorem prime_11945621 : Nat.Prime 11945621 := by
  apply prime_of_checked 11945621 2 [2,2,5,127,4703] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11945621)^((11945621-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 11945621)^((11945621-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 11945621)^((11945621-1)/127)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4703 : (2 : ZMod 11945621)^((11945621-1)/4703)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_127,h127,prime_4703,h4703,True.intro⟩

theorem prime_2999975475457 : Nat.Prime 2999975475457 := by
  apply prime_of_checked 2999975475457 5 [2,2,2,2,2,2,2,2,3,3,109,11945621] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999975475457)^((2999975475457-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999975475457)^((2999975475457-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (5 : ZMod 2999975475457)^((2999975475457-1)/109)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11945621 : (5 : ZMod 2999975475457)^((2999975475457-1)/11945621)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_109,h109,prime_11945621,h11945621,True.intro⟩

theorem prime_21367243 : Nat.Prime 21367243 := by
  apply prime_of_checked 21367243 3 [2,3,3,13,127,719] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 21367243)^((21367243-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 21367243)^((21367243-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 21367243)^((21367243-1)/13)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (3 : ZMod 21367243)^((21367243-1)/127)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h719 : (3 : ZMod 21367243)^((21367243-1)/719)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_127,h127,prime_719,h719,True.intro⟩

theorem prime_2999960917201 : Nat.Prime 2999960917201 := by
  apply prime_of_checked 2999960917201 7 [2,2,2,2,3,3,3,5,5,13,21367243] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999960917201)^((2999960917201-1)/2)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2999960917201)^((2999960917201-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2999960917201)^((2999960917201-1)/5)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 2999960917201)^((2999960917201-1)/13)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h21367243 : (7 : ZMod 2999960917201)^((2999960917201-1)/21367243)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_13,h13,prime_21367243,h21367243,True.intro⟩

theorem prime_179 : Nat.Prime 179 := by
  decide +kernel

theorem prime_4347911 : Nat.Prime 4347911 := by
  apply prime_of_checked 4347911 7 [2,5,7,179,347] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 4347911)^((4347911-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 4347911)^((4347911-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 4347911)^((4347911-1)/7)≠1 := power_ne_one [false,true,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (7 : ZMod 4347911)^((4347911-1)/179)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (7 : ZMod 4347911)^((4347911-1)/347)≠1 := power_ne_one [false,true,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_179,h179,prime_347,h347,True.intro⟩

theorem prime_249996186679 : Nat.Prime 249996186679 := by
  apply prime_of_checked 249996186679 3 [2,3,7,37,37,4347911] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 249996186679)^((249996186679-1)/2)≠1 := power_ne_one [true,true,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 249996186679)^((249996186679-1)/3)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 249996186679)^((249996186679-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 249996186679)^((249996186679-1)/37)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4347911 : (3 : ZMod 249996186679)^((249996186679-1)/4347911)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_37,h37,prime_37,h37,prime_4347911,h4347911,True.intro⟩

theorem prime_2999954240149 : Nat.Prime 2999954240149 := by
  apply prime_of_checked 2999954240149 2 [2,2,3,249996186679] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999954240149)^((2999954240149-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999954240149)^((2999954240149-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h249996186679 : (2 : ZMod 2999954240149)^((2999954240149-1)/249996186679)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_249996186679,h249996186679,True.intro⟩

theorem prime_1009 : Nat.Prime 1009 := by
  decide +kernel

theorem prime_131171 : Nat.Prime 131171 := by
  apply prime_of_checked 131171 6 [2,5,13,1009] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 131171)^((131171-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 131171)^((131171-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 131171)^((131171-1)/13)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1009 : (6 : ZMod 131171)^((131171-1)/1009)≠1 := power_ne_one [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_13,h13,prime_1009,h1009,True.intro⟩

theorem prime_208561891 : Nat.Prime 208561891 := by
  apply prime_of_checked 208561891 2 [2,3,5,53,131171] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 208561891)^((208561891-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 208561891)^((208561891-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 208561891)^((208561891-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 208561891)^((208561891-1)/53)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h131171 : (2 : ZMod 208561891)^((208561891-1)/131171)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_53,h53,prime_131171,h131171,True.intro⟩

theorem prime_1499977120073 : Nat.Prime 1499977120073 := by
  apply prime_of_checked 1499977120073 3 [2,2,2,29,31,208561891] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1499977120073)^((1499977120073-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 1499977120073)^((1499977120073-1)/29)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 1499977120073)^((1499977120073-1)/31)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h208561891 : (3 : ZMod 1499977120073)^((1499977120073-1)/208561891)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_29,h29,prime_31,h31,prime_208561891,h208561891,True.intro⟩

theorem prime_2999954240147 : Nat.Prime 2999954240147 := by
  apply prime_of_checked 2999954240147 2 [2,1499977120073] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999954240147)^((2999954240147-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499977120073 : (2 : ZMod 2999954240147)^((2999954240147-1)/1499977120073)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499977120073,h1499977120073,True.intro⟩

theorem prime_5167 : Nat.Prime 5167 := by
  decide +kernel

theorem prime_1330946863 : Nat.Prime 1330946863 := by
  apply prime_of_checked 1330946863 3 [2,3,7,5167,6133] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1330946863)^((1330946863-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1330946863)^((1330946863-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1330946863)^((1330946863-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5167 : (3 : ZMod 1330946863)^((1330946863-1)/5167)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6133 : (3 : ZMod 1330946863)^((1330946863-1)/6133)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_5167,h5167,prime_6133,h6133,True.intro⟩

theorem prime_2999954229203 : Nat.Prime 2999954229203 := by
  apply prime_of_checked 2999954229203 2 [2,7,7,23,1330946863] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999954229203)^((2999954229203-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2999954229203)^((2999954229203-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2999954229203)^((2999954229203-1)/23)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1330946863 : (2 : ZMod 2999954229203)^((2999954229203-1)/1330946863)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_23,h23,prime_1330946863,h1330946863,True.intro⟩

theorem prime_29269 : Nat.Prime 29269 := by
  apply prime_of_checked 29269 6 [2,2,3,3,3,271] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 29269)^((29269-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 29269)^((29269-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (6 : ZMod 29269)^((29269-1)/271)≠1 := power_ne_one [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_271,h271,True.intro⟩

theorem prime_44430343 : Nat.Prime 44430343 := by
  apply prime_of_checked 44430343 3 [2,3,11,23,29269] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 44430343)^((44430343-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 44430343)^((44430343-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 44430343)^((44430343-1)/11)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 44430343)^((44430343-1)/23)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29269 : (3 : ZMod 44430343)^((44430343-1)/29269)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_23,h23,prime_29269,h29269,True.intro⟩

theorem prime_1499968379681 : Nat.Prime 1499968379681 := by
  apply prime_of_checked 1499968379681 3 [2,2,2,2,2,5,211,44430343] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1499968379681)^((1499968379681-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1499968379681)^((1499968379681-1)/5)≠1 := power_ne_one [false,false,false,false,false,true,false,true,false,false,false,true,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (3 : ZMod 1499968379681)^((1499968379681-1)/211)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h44430343 : (3 : ZMod 1499968379681)^((1499968379681-1)/44430343)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_211,h211,prime_44430343,h44430343,True.intro⟩

theorem prime_2999936759363 : Nat.Prime 2999936759363 := by
  apply prime_of_checked 2999936759363 2 [2,1499968379681] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999936759363)^((2999936759363-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1499968379681 : (2 : ZMod 2999936759363)^((2999936759363-1)/1499968379681)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1499968379681,h1499968379681,True.intro⟩

theorem prime_8111 : Nat.Prime 8111 := by
  decide +kernel

theorem prime_16223 : Nat.Prime 16223 := by
  apply prime_of_checked 16223 5 [2,8111] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 16223)^((16223-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8111 : (5 : ZMod 16223)^((16223-1)/8111)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_8111,h8111,True.intro⟩

theorem prime_1697 : Nat.Prime 1697 := by
  decide +kernel

theorem prime_13577 : Nat.Prime 13577 := by
  apply prime_of_checked 13577 3 [2,2,2,1697] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 13577)^((13577-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1697 : (3 : ZMod 13577)^((13577-1)/1697)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_1697,h1697,True.intro⟩

theorem prime_92459371 : Nat.Prime 92459371 := by
  apply prime_of_checked 92459371 11 [2,3,5,227,13577] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 92459371)^((92459371-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 92459371)^((92459371-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,false,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 92459371)^((92459371-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,false,true,false,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h227 : (11 : ZMod 92459371)^((92459371-1)/227)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13577 : (11 : ZMod 92459371)^((92459371-1)/13577)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_227,h227,prime_13577,h13577,True.intro⟩

theorem prime_2999936751467 : Nat.Prime 2999936751467 := by
  apply prime_of_checked 2999936751467 2 [2,16223,92459371] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999936751467)^((2999936751467-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h16223 : (2 : ZMod 2999936751467)^((2999936751467-1)/16223)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h92459371 : (2 : ZMod 2999936751467)^((2999936751467-1)/92459371)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_16223,h16223,prime_92459371,h92459371,True.intro⟩

theorem prime_647 : Nat.Prime 647 := by
  decide +kernel

theorem prime_5623 : Nat.Prime 5623 := by
  decide +kernel

theorem prime_33739 : Nat.Prime 33739 := by
  apply prime_of_checked 33739 2 [2,3,5623] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 33739)^((33739-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 33739)^((33739-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5623 : (2 : ZMod 33739)^((33739-1)/5623)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5623,h5623,True.intro⟩

theorem prime_1147127 : Nat.Prime 1147127 := by
  apply prime_of_checked 1147127 5 [2,17,33739] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1147127)^((1147127-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 1147127)^((1147127-1)/17)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h33739 : (5 : ZMod 1147127)^((1147127-1)/33739)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_33739,h33739,True.intro⟩

theorem prime_2999936705099 : Nat.Prime 2999936705099 := by
  apply prime_of_checked 2999936705099 2 [2,43,47,647,1147127] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999936705099)^((2999936705099-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 2999936705099)^((2999936705099-1)/43)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2999936705099)^((2999936705099-1)/47)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h647 : (2 : ZMod 2999936705099)^((2999936705099-1)/647)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1147127 : (2 : ZMod 2999936705099)^((2999936705099-1)/1147127)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_47,h47,prime_647,h647,prime_1147127,h1147127,True.intro⟩

theorem prime_60209 : Nat.Prime 60209 := by
  apply prime_of_checked 60209 3 [2,2,2,2,53,71] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 60209)^((60209-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 60209)^((60209-1)/53)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (3 : ZMod 60209)^((60209-1)/71)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_53,h53,prime_71,h71,True.intro⟩

theorem prime_41664629 : Nat.Prime 41664629 := by
  apply prime_of_checked 41664629 2 [2,2,173,60209] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 41664629)^((41664629-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 41664629)^((41664629-1)/173)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h60209 : (2 : ZMod 41664629)^((41664629-1)/60209)≠1 := power_ne_one [false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_173,h173,prime_60209,h60209,True.intro⟩

end A154258.FourthWindowPrimes
