import KernelPratt
import FourthPratt001
import FourthPratt009
import FourthPratt003
import FourthPratt006
import FourthPratt002
import FourthPratt007
import FourthPratt005
import FourthPratt008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2998910867429 : Nat.Prime 2998910867429 := by
  apply prime_of_checked 2998910867429 3 [2,2,7,43,23201,107357] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2998910867429)^((2998910867429-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2998910867429)^((2998910867429-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 2998910867429)^((2998910867429-1)/43)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23201 : (3 : ZMod 2998910867429)^((2998910867429-1)/23201)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107357 : (3 : ZMod 2998910867429)^((2998910867429-1)/107357)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_43,h43,prime_23201,h23201,prime_107357,h107357,True.intro⟩

theorem prime_313 : Nat.Prime 313 := by
  decide +kernel

theorem prime_2467 : Nat.Prime 2467 := by
  decide +kernel

theorem prime_92660521 : Nat.Prime 92660521 := by
  apply prime_of_checked 92660521 22 [2,2,2,3,5,313,2467] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (22 : ZMod 92660521)^((92660521-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (22 : ZMod 92660521)^((92660521-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (22 : ZMod 92660521)^((92660521-1)/5)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (22 : ZMod 92660521)^((92660521-1)/313)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2467 : (22 : ZMod 92660521)^((92660521-1)/2467)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_313,h313,prime_2467,h2467,True.intro⟩

theorem prime_5374310219 : Nat.Prime 5374310219 := by
  apply prime_of_checked 5374310219 2 [2,29,92660521] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 5374310219)^((5374310219-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 5374310219)^((5374310219-1)/29)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h92660521 : (2 : ZMod 5374310219)^((5374310219-1)/92660521)≠1 := power_ne_one [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_29,h29,prime_92660521,h92660521,True.intro⟩

theorem prime_2998865102203 : Nat.Prime 2998865102203 := by
  apply prime_of_checked 2998865102203 2 [2,3,3,31,5374310219] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2998865102203)^((2998865102203-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2998865102203)^((2998865102203-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 2998865102203)^((2998865102203-1)/31)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5374310219 : (2 : ZMod 2998865102203)^((2998865102203-1)/5374310219)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_31,h31,prime_5374310219,h5374310219,True.intro⟩

theorem prime_337 : Nat.Prime 337 := by
  decide +kernel

theorem prime_53471791 : Nat.Prime 53471791 := by
  apply prime_of_checked 53471791 6 [2,3,3,5,41,43,337] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 53471791)^((53471791-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 53471791)^((53471791-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 53471791)^((53471791-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (6 : ZMod 53471791)^((53471791-1)/41)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (6 : ZMod 53471791)^((53471791-1)/43)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h337 : (6 : ZMod 53471791)^((53471791-1)/337)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_41,h41,prime_43,h43,prime_337,h337,True.intro⟩

theorem prime_2998163321371 : Nat.Prime 2998163321371 := by
  apply prime_of_checked 2998163321371 3 [2,3,3,5,7,89,53471791] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2998163321371)^((2998163321371-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2998163321371)^((2998163321371-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2998163321371)^((2998163321371-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2998163321371)^((2998163321371-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 2998163321371)^((2998163321371-1)/89)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53471791 : (3 : ZMod 2998163321371)^((2998163321371-1)/53471791)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_7,h7,prime_89,h89,prime_53471791,h53471791,True.intro⟩

theorem prime_1103 : Nat.Prime 1103 := by
  decide +kernel

theorem prime_128203 : Nat.Prime 128203 := by
  apply prime_of_checked 128203 2 [2,3,23,929] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 128203)^((128203-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 128203)^((128203-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 128203)^((128203-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h929 : (2 : ZMod 128203)^((128203-1)/929)≠1 := power_ne_one [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_929,h929,True.intro⟩

theorem prime_1282031 : Nat.Prime 1282031 := by
  apply prime_of_checked 1282031 11 [2,5,128203] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 1282031)^((1282031-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 1282031)^((1282031-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h128203 : (11 : ZMod 1282031)^((1282031-1)/128203)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_128203,h128203,True.intro⟩

theorem prime_679476431 : Nat.Prime 679476431 := by
  apply prime_of_checked 679476431 7 [2,5,53,1282031] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 679476431)^((679476431-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 679476431)^((679476431-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (7 : ZMod 679476431)^((679476431-1)/53)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1282031 : (7 : ZMod 679476431)^((679476431-1)/1282031)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_53,h53,prime_1282031,h1282031,True.intro⟩

theorem prime_2997850013573 : Nat.Prime 2997850013573 := by
  apply prime_of_checked 2997850013573 2 [2,2,1103,679476431] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2997850013573)^((2997850013573-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,true,true,true,true,true,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1103 : (2 : ZMod 2997850013573)^((2997850013573-1)/1103)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h679476431 : (2 : ZMod 2997850013573)^((2997850013573-1)/679476431)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_1103,h1103,prime_679476431,h679476431,True.intro⟩

theorem prime_5672713027 : Nat.Prime 5672713027 := by
  apply prime_of_checked 5672713027 3 [2,3,29,79,409,1009] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 5672713027)^((5672713027-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5672713027)^((5672713027-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 5672713027)^((5672713027-1)/29)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 5672713027)^((5672713027-1)/79)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h409 : (3 : ZMod 5672713027)^((5672713027-1)/409)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1009 : (3 : ZMod 5672713027)^((5672713027-1)/1009)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29,h29,prime_79,h79,prime_409,h409,prime_1009,h1009,True.intro⟩

theorem prime_22690852109 : Nat.Prime 22690852109 := by
  apply prime_of_checked 22690852109 2 [2,2,5672713027] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 22690852109)^((22690852109-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5672713027 : (2 : ZMod 22690852109)^((22690852109-1)/5672713027)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5672713027,h5672713027,True.intro⟩

theorem prime_2995192478389 : Nat.Prime 2995192478389 := by
  apply prime_of_checked 2995192478389 6 [2,2,3,11,22690852109] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2995192478389)^((2995192478389-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2995192478389)^((2995192478389-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 2995192478389)^((2995192478389-1)/11)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h22690852109 : (6 : ZMod 2995192478389)^((2995192478389-1)/22690852109)≠1 := power_ne_one [false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_22690852109,h22690852109,True.intro⟩

theorem prime_983 : Nat.Prime 983 := by
  decide +kernel

theorem prime_2039 : Nat.Prime 2039 := by
  decide +kernel

theorem prime_20749 : Nat.Prime 20749 := by
  apply prime_of_checked 20749 2 [2,2,3,7,13,19] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 20749)^((20749-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 20749)^((20749-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 20749)^((20749-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 20749)^((20749-1)/13)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 20749)^((20749-1)/19)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_19,h19,True.intro⟩

theorem prime_82997 : Nat.Prime 82997 := by
  apply prime_of_checked 82997 2 [2,2,20749] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 82997)^((82997-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h20749 : (2 : ZMod 82997)^((82997-1)/20749)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_20749,h20749,True.intro⟩

theorem prime_2994371243803 : Nat.Prime 2994371243803 := by
  apply prime_of_checked 2994371243803 2 [2,3,3,983,2039,82997] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994371243803)^((2994371243803-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2994371243803)^((2994371243803-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h983 : (2 : ZMod 2994371243803)^((2994371243803-1)/983)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2039 : (2 : ZMod 2994371243803)^((2994371243803-1)/2039)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h82997 : (2 : ZMod 2994371243803)^((2994371243803-1)/82997)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_983,h983,prime_2039,h2039,prime_82997,h82997,True.intro⟩

theorem prime_3877 : Nat.Prime 3877 := by
  decide +kernel

theorem prime_4519 : Nat.Prime 4519 := by
  decide +kernel

theorem prime_2994371058331 : Nat.Prime 2994371058331 := by
  apply prime_of_checked 2994371058331 3 [2,3,3,3,3,5,211,3877,4519] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2994371058331)^((2994371058331-1)/2)≠1 := power_ne_one [true,false,true,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2994371058331)^((2994371058331-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2994371058331)^((2994371058331-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (3 : ZMod 2994371058331)^((2994371058331-1)/211)≠1 := power_ne_one [false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3877 : (3 : ZMod 2994371058331)^((2994371058331-1)/3877)≠1 := power_ne_one [false,true,false,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4519 : (3 : ZMod 2994371058331)^((2994371058331-1)/4519)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_211,h211,prime_3877,h3877,prime_4519,h4519,True.intro⟩

theorem prime_7079 : Nat.Prime 7079 := by
  decide +kernel

theorem prime_9791 : Nat.Prime 9791 := by
  decide +kernel

theorem prime_19583 : Nat.Prime 19583 := by
  apply prime_of_checked 19583 5 [2,9791] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 19583)^((19583-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9791 : (5 : ZMod 19583)^((19583-1)/9791)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_9791,h9791,True.intro⟩

theorem prime_1762471 : Nat.Prime 1762471 := by
  apply prime_of_checked 1762471 6 [2,3,3,5,19583] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 1762471)^((1762471-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 1762471)^((1762471-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 1762471)^((1762471-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19583 : (6 : ZMod 1762471)^((1762471-1)/19583)≠1 := power_ne_one [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_19583,h19583,True.intro⟩

theorem prime_299436773017 : Nat.Prime 299436773017 := by
  apply prime_of_checked 299436773017 5 [2,2,2,3,7079,1762471] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 299436773017)^((299436773017-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 299436773017)^((299436773017-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7079 : (5 : ZMod 299436773017)^((299436773017-1)/7079)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1762471 : (5 : ZMod 299436773017)^((299436773017-1)/1762471)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7079,h7079,prime_1762471,h1762471,True.intro⟩

theorem prime_2994367730171 : Nat.Prime 2994367730171 := by
  apply prime_of_checked 2994367730171 2 [2,5,299436773017] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994367730171)^((2994367730171-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2994367730171)^((2994367730171-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h299436773017 : (2 : ZMod 2994367730171)^((2994367730171-1)/299436773017)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_299436773017,h299436773017,True.intro⟩

theorem prime_182158967 : Nat.Prime 182158967 := by
  apply prime_of_checked 182158967 5 [2,11,11,19,173,229] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 182158967)^((182158967-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 182158967)^((182158967-1)/11)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 182158967)^((182158967-1)/19)≠1 := power_ne_one [false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (5 : ZMod 182158967)^((182158967-1)/173)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (5 : ZMod 182158967)^((182158967-1)/229)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_11,h11,prime_19,h19,prime_173,h173,prime_229,h229,True.intro⟩

theorem prime_9107948351 : Nat.Prime 9107948351 := by
  apply prime_of_checked 9107948351 17 [2,5,5,182158967] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 9107948351)^((9107948351-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 9107948351)^((9107948351-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h182158967 : (17 : ZMod 9107948351)^((9107948351-1)/182158967)≠1 := power_ne_one [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_182158967,h182158967,True.intro⟩

theorem prime_18215896703 : Nat.Prime 18215896703 := by
  apply prime_of_checked 18215896703 5 [2,9107948351] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 18215896703)^((18215896703-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9107948351 : (5 : ZMod 18215896703)^((18215896703-1)/9107948351)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_9107948351,h9107948351,True.intro⟩

theorem prime_2987407059293 : Nat.Prime 2987407059293 := by
  apply prime_of_checked 2987407059293 2 [2,2,41,18215896703] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,true,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2987407059293)^((2987407059293-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,true,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 2987407059293)^((2987407059293-1)/41)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18215896703 : (2 : ZMod 2987407059293)^((2987407059293-1)/18215896703)≠1 := power_ne_one [false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_41,h41,prime_18215896703,h18215896703,True.intro⟩

theorem prime_131 : Nat.Prime 131 := by
  decide +kernel

theorem prime_751 : Nat.Prime 751 := by
  decide +kernel

theorem prime_3271357 : Nat.Prime 3271357 := by
  apply prime_of_checked 3271357 2 [2,2,3,3,11,11,751] (by decide +kernel)
  · exact power_one [false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3271357)^((3271357-1)/2)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3271357)^((3271357-1)/3)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3271357)^((3271357-1)/11)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h751 : (2 : ZMod 3271357)^((3271357-1)/751)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_11,h11,prime_751,h751,True.intro⟩

end A154258.FourthWindowPrimes
