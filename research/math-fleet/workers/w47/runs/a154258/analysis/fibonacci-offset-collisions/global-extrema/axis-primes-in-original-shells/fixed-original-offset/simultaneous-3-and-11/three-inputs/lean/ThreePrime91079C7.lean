import Mathlib
import ThreePrime91079C6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

theorem prime16958969 : Nat.Prime 16958969 := by
  apply prime_of_checked 16958969 3 [2,2,2,13,29,5623] (by decide +kernel)
  · exact @power_one 16958969 3 (16958969-1) [false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 16958969)^((16958969-1)/2) ≠ 1 :=
      @power_ne_one 16958969 3 ((16958969-1)/2) [false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 16958969)^((16958969-1)/13) ≠ 1 :=
      @power_ne_one 16958969 3 ((16958969-1)/13) [false,false,false,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 16958969)^((16958969-1)/29) ≠ 1 :=
      @power_ne_one 16958969 3 ((16958969-1)/29) [false,false,false,true,true,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5623 : (3 : ZMod 16958969)^((16958969-1)/5623) ≠ 1 :=
      @power_ne_one 16958969 3 ((16958969-1)/5623) [false,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime29,h29,prime5623,h5623,True.intro⟩

theorem prime19026053 : Nat.Prime 19026053 := by
  apply prime_of_checked 19026053 2 [2,2,4756513] (by decide +kernel)
  · exact @power_one 19026053 2 (19026053-1) [false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19026053)^((19026053-1)/2) ≠ 1 :=
      @power_ne_one 19026053 2 ((19026053-1)/2) [false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4756513 : (2 : ZMod 19026053)^((19026053-1)/4756513) ≠ 1 :=
      @power_ne_one 19026053 2 ((19026053-1)/4756513) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime4756513,h4756513,True.intro⟩

theorem prime24862771 : Nat.Prime 24862771 := by
  apply prime_of_checked 24862771 2 [2,3,3,5,23,12011] (by decide +kernel)
  · exact @power_one 24862771 2 (24862771-1) [false,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 24862771)^((24862771-1)/2) ≠ 1 :=
      @power_ne_one 24862771 2 ((24862771-1)/2) [true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 24862771)^((24862771-1)/3) ≠ 1 :=
      @power_ne_one 24862771 2 ((24862771-1)/3) [false,true,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 24862771)^((24862771-1)/5) ≠ 1 :=
      @power_ne_one 24862771 2 ((24862771-1)/5) [false,true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 24862771)^((24862771-1)/23) ≠ 1 :=
      @power_ne_one 24862771 2 ((24862771-1)/23) [false,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12011 : (2 : ZMod 24862771)^((24862771-1)/12011) ≠ 1 :=
      @power_ne_one 24862771 2 ((24862771-1)/12011) [false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime23,h23,prime12011,h12011,True.intro⟩

theorem prime25137523 : Nat.Prime 25137523 := by
  apply prime_of_checked 25137523 13 [2,3,3,1396529] (by decide +kernel)
  · exact @power_one 25137523 13 (25137523-1) [false,true,false,false,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 25137523)^((25137523-1)/2) ≠ 1 :=
      @power_ne_one 25137523 13 ((25137523-1)/2) [true,false,false,true,true,true,false,true,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 25137523)^((25137523-1)/3) ≠ 1 :=
      @power_ne_one 25137523 13 ((25137523-1)/3) [false,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1396529 : (13 : ZMod 25137523)^((25137523-1)/1396529) ≠ 1 :=
      @power_ne_one 25137523 13 ((25137523-1)/1396529) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime1396529,h1396529,True.intro⟩

theorem prime27318191 : Nat.Prime 27318191 := by
  apply prime_of_checked 27318191 17 [2,5,2731819] (by decide +kernel)
  · exact @power_one 27318191 17 (27318191-1) [false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 27318191)^((27318191-1)/2) ≠ 1 :=
      @power_ne_one 27318191 17 ((27318191-1)/2) [true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 27318191)^((27318191-1)/5) ≠ 1 :=
      @power_ne_one 27318191 17 ((27318191-1)/5) [false,true,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2731819 : (17 : ZMod 27318191)^((27318191-1)/2731819) ≠ 1 :=
      @power_ne_one 27318191 17 ((27318191-1)/2731819) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime2731819,h2731819,True.intro⟩

theorem prime28010783 : Nat.Prime 28010783 := by
  apply prime_of_checked 28010783 5 [2,1471,9521] (by decide +kernel)
  · exact @power_one 28010783 5 (28010783-1) [false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 28010783)^((28010783-1)/2) ≠ 1 :=
      @power_ne_one 28010783 5 ((28010783-1)/2) [true,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1471 : (5 : ZMod 28010783)^((28010783-1)/1471) ≠ 1 :=
      @power_ne_one 28010783 5 ((28010783-1)/1471) [false,true,false,false,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9521 : (5 : ZMod 28010783)^((28010783-1)/9521) ≠ 1 :=
      @power_ne_one 28010783 5 ((28010783-1)/9521) [false,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1471,h1471,prime9521,h9521,True.intro⟩

theorem prime37021577 : Nat.Prime 37021577 := by
  apply prime_of_checked 37021577 3 [2,2,2,19,151,1613] (by decide +kernel)
  · exact @power_one 37021577 3 (37021577-1) [false,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 37021577)^((37021577-1)/2) ≠ 1 :=
      @power_ne_one 37021577 3 ((37021577-1)/2) [false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 37021577)^((37021577-1)/19) ≠ 1 :=
      @power_ne_one 37021577 3 ((37021577-1)/19) [false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 37021577)^((37021577-1)/151) ≠ 1 :=
      @power_ne_one 37021577 3 ((37021577-1)/151) [false,false,false,true,true,true,false,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1613 : (3 : ZMod 37021577)^((37021577-1)/1613) ≠ 1 :=
      @power_ne_one 37021577 3 ((37021577-1)/1613) [false,false,false,true,false,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime19,h19,prime151,h151,prime1613,h1613,True.intro⟩

theorem prime38052107 : Nat.Prime 38052107 := by
  apply prime_of_checked 38052107 2 [2,19026053] (by decide +kernel)
  · exact @power_one 38052107 2 (38052107-1) [false,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 38052107)^((38052107-1)/2) ≠ 1 :=
      @power_ne_one 38052107 2 ((38052107-1)/2) [true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19026053 : (2 : ZMod 38052107)^((38052107-1)/19026053) ≠ 1 :=
      @power_ne_one 38052107 2 ((38052107-1)/19026053) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19026053,h19026053,True.intro⟩

theorem prime41895859 : Nat.Prime 41895859 := by
  apply prime_of_checked 41895859 2 [2,3,6982643] (by decide +kernel)
  · exact @power_one 41895859 2 (41895859-1) [false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 41895859)^((41895859-1)/2) ≠ 1 :=
      @power_ne_one 41895859 2 ((41895859-1)/2) [true,false,false,true,true,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 41895859)^((41895859-1)/3) ≠ 1 :=
      @power_ne_one 41895859 2 ((41895859-1)/3) [false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6982643 : (2 : ZMod 41895859)^((41895859-1)/6982643) ≠ 1 :=
      @power_ne_one 41895859 2 ((41895859-1)/6982643) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime6982643,h6982643,True.intro⟩

theorem prime48082543 : Nat.Prime 48082543 := by
  apply prime_of_checked 48082543 5 [2,3,8013757] (by decide +kernel)
  · exact @power_one 48082543 5 (48082543-1) [false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 48082543)^((48082543-1)/2) ≠ 1 :=
      @power_ne_one 48082543 5 ((48082543-1)/2) [true,true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 48082543)^((48082543-1)/3) ≠ 1 :=
      @power_ne_one 48082543 5 ((48082543-1)/3) [false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8013757 : (5 : ZMod 48082543)^((48082543-1)/8013757) ≠ 1 :=
      @power_ne_one 48082543 5 ((48082543-1)/8013757) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime8013757,h8013757,True.intro⟩

theorem prime49233367 : Nat.Prime 49233367 := by
  apply prime_of_checked 49233367 3 [2,3,3,3,7,13,43,233] (by decide +kernel)
  · exact @power_one 49233367 3 (49233367-1) [false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 49233367)^((49233367-1)/2) ≠ 1 :=
      @power_ne_one 49233367 3 ((49233367-1)/2) [true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 49233367)^((49233367-1)/3) ≠ 1 :=
      @power_ne_one 49233367 3 ((49233367-1)/3) [false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 49233367)^((49233367-1)/7) ≠ 1 :=
      @power_ne_one 49233367 3 ((49233367-1)/7) [false,true,false,true,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 49233367)^((49233367-1)/13) ≠ 1 :=
      @power_ne_one 49233367 3 ((49233367-1)/13) [false,true,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 49233367)^((49233367-1)/43) ≠ 1 :=
      @power_ne_one 49233367 3 ((49233367-1)/43) [false,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (3 : ZMod 49233367)^((49233367-1)/233) ≠ 1 :=
      @power_ne_one 49233367 3 ((49233367-1)/233) [false,true,true,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime13,h13,prime43,h43,prime233,h233,True.intro⟩

theorem prime49374967 : Nat.Prime 49374967 := by
  apply prime_of_checked 49374967 3 [2,3,8229161] (by decide +kernel)
  · exact @power_one 49374967 3 (49374967-1) [false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 49374967)^((49374967-1)/2) ≠ 1 :=
      @power_ne_one 49374967 3 ((49374967-1)/2) [true,true,false,true,true,true,true,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 49374967)^((49374967-1)/3) ≠ 1 :=
      @power_ne_one 49374967 3 ((49374967-1)/3) [false,true,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8229161 : (3 : ZMod 49374967)^((49374967-1)/8229161) ≠ 1 :=
      @power_ne_one 49374967 3 ((49374967-1)/8229161) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime8229161,h8229161,True.intro⟩

theorem prime50228011 : Nat.Prime 50228011 := by
  apply prime_of_checked 50228011 2 [2,3,3,5,7,61,1307] (by decide +kernel)
  · exact @power_one 50228011 2 (50228011-1) [false,true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 50228011)^((50228011-1)/2) ≠ 1 :=
      @power_ne_one 50228011 2 ((50228011-1)/2) [true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 50228011)^((50228011-1)/3) ≠ 1 :=
      @power_ne_one 50228011 2 ((50228011-1)/3) [false,true,true,true,false,false,false,false,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 50228011)^((50228011-1)/5) ≠ 1 :=
      @power_ne_one 50228011 2 ((50228011-1)/5) [false,true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 50228011)^((50228011-1)/7) ≠ 1 :=
      @power_ne_one 50228011 2 ((50228011-1)/7) [false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 50228011)^((50228011-1)/61) ≠ 1 :=
      @power_ne_one 50228011 2 ((50228011-1)/61) [false,true,false,false,true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1307 : (2 : ZMod 50228011)^((50228011-1)/1307) ≠ 1 :=
      @power_ne_one 50228011 2 ((50228011-1)/1307) [false,true,true,true,true,false,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime61,h61,prime1307,h1307,True.intro⟩

theorem prime52443899 : Nat.Prime 52443899 := by
  apply prime_of_checked 52443899 2 [2,13,2017073] (by decide +kernel)
  · exact @power_one 52443899 2 (52443899-1) [false,true,false,true,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 52443899)^((52443899-1)/2) ≠ 1 :=
      @power_ne_one 52443899 2 ((52443899-1)/2) [true,false,true,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 52443899)^((52443899-1)/13) ≠ 1 :=
      @power_ne_one 52443899 2 ((52443899-1)/13) [false,true,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2017073 : (2 : ZMod 52443899)^((52443899-1)/2017073) ≠ 1 :=
      @power_ne_one 52443899 2 ((52443899-1)/2017073) [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime2017073,h2017073,True.intro⟩

theorem prime53372393 : Nat.Prime 53372393 := by
  apply prime_of_checked 53372393 3 [2,2,2,6671549] (by decide +kernel)
  · exact @power_one 53372393 3 (53372393-1) [false,false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 53372393)^((53372393-1)/2) ≠ 1 :=
      @power_ne_one 53372393 3 ((53372393-1)/2) [false,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6671549 : (3 : ZMod 53372393)^((53372393-1)/6671549) ≠ 1 :=
      @power_ne_one 53372393 3 ((53372393-1)/6671549) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime6671549,h6671549,True.intro⟩

theorem prime55203023 : Nat.Prime 55203023 := by
  apply prime_of_checked 55203023 5 [2,7,773,5101] (by decide +kernel)
  · exact @power_one 55203023 5 (55203023-1) [false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 55203023)^((55203023-1)/2) ≠ 1 :=
      @power_ne_one 55203023 5 ((55203023-1)/2) [true,true,true,false,false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 55203023)^((55203023-1)/7) ≠ 1 :=
      @power_ne_one 55203023 5 ((55203023-1)/7) [false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h773 : (5 : ZMod 55203023)^((55203023-1)/773) ≠ 1 :=
      @power_ne_one 55203023 5 ((55203023-1)/773) [false,true,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5101 : (5 : ZMod 55203023)^((55203023-1)/5101) ≠ 1 :=
      @power_ne_one 55203023 5 ((55203023-1)/5101) [false,true,true,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime773,h773,prime5101,h5101,True.intro⟩

theorem prime61845977 : Nat.Prime 61845977 := by
  apply prime_of_checked 61845977 3 [2,2,2,151,51197] (by decide +kernel)
  · exact @power_one 61845977 3 (61845977-1) [false,false,false,true,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 61845977)^((61845977-1)/2) ≠ 1 :=
      @power_ne_one 61845977 3 ((61845977-1)/2) [false,false,true,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (3 : ZMod 61845977)^((61845977-1)/151) ≠ 1 :=
      @power_ne_one 61845977 3 ((61845977-1)/151) [false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h51197 : (3 : ZMod 61845977)^((61845977-1)/51197) ≠ 1 :=
      @power_ne_one 61845977 3 ((61845977-1)/51197) [false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime151,h151,prime51197,h51197,True.intro⟩

theorem prime64807661 : Nat.Prime 64807661 := by
  apply prime_of_checked 64807661 2 [2,2,5,101,32083] (by decide +kernel)
  · exact @power_one 64807661 2 (64807661-1) [false,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 64807661)^((64807661-1)/2) ≠ 1 :=
      @power_ne_one 64807661 2 ((64807661-1)/2) [false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 64807661)^((64807661-1)/5) ≠ 1 :=
      @power_ne_one 64807661 2 ((64807661-1)/5) [false,false,true,true,true,true,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 64807661)^((64807661-1)/101) ≠ 1 :=
      @power_ne_one 64807661 2 ((64807661-1)/101) [false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h32083 : (2 : ZMod 64807661)^((64807661-1)/32083) ≠ 1 :=
      @power_ne_one 64807661 2 ((64807661-1)/32083) [false,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime101,h101,prime32083,h32083,True.intro⟩

theorem prime69128131 : Nat.Prime 69128131 := by
  apply prime_of_checked 69128131 3 [2,3,5,2304271] (by decide +kernel)
  · exact @power_one 69128131 3 (69128131-1) [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 69128131)^((69128131-1)/2) ≠ 1 :=
      @power_ne_one 69128131 3 ((69128131-1)/2) [true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 69128131)^((69128131-1)/3) ≠ 1 :=
      @power_ne_one 69128131 3 ((69128131-1)/3) [false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 69128131)^((69128131-1)/5) ≠ 1 :=
      @power_ne_one 69128131 3 ((69128131-1)/5) [false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2304271 : (3 : ZMod 69128131)^((69128131-1)/2304271) ≠ 1 :=
      @power_ne_one 69128131 3 ((69128131-1)/2304271) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime2304271,h2304271,True.intro⟩

theorem prime84646721 : Nat.Prime 84646721 := by
  apply prime_of_checked 84646721 3 [2,2,2,2,2,2,5,83,3187] (by decide +kernel)
  · exact @power_one 84646721 3 (84646721-1) [false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 84646721)^((84646721-1)/2) ≠ 1 :=
      @power_ne_one 84646721 3 ((84646721-1)/2) [false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 84646721)^((84646721-1)/5) ≠ 1 :=
      @power_ne_one 84646721 3 ((84646721-1)/5) [false,false,false,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 84646721)^((84646721-1)/83) ≠ 1 :=
      @power_ne_one 84646721 3 ((84646721-1)/83) [false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3187 : (3 : ZMod 84646721)^((84646721-1)/3187) ≠ 1 :=
      @power_ne_one 84646721 3 ((84646721-1)/3187) [false,false,false,false,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime83,h83,prime3187,h3187,True.intro⟩

theorem prime90094643 : Nat.Prime 90094643 := by
  apply prime_of_checked 90094643 2 [2,11,107,38273] (by decide +kernel)
  · exact @power_one 90094643 2 (90094643-1) [false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 90094643)^((90094643-1)/2) ≠ 1 :=
      @power_ne_one 90094643 2 ((90094643-1)/2) [true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 90094643)^((90094643-1)/11) ≠ 1 :=
      @power_ne_one 90094643 2 ((90094643-1)/11) [false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 90094643)^((90094643-1)/107) ≠ 1 :=
      @power_ne_one 90094643 2 ((90094643-1)/107) [false,true,true,false,true,false,false,false,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h38273 : (2 : ZMod 90094643)^((90094643-1)/38273) ≠ 1 :=
      @power_ne_one 90094643 2 ((90094643-1)/38273) [false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime107,h107,prime38273,h38273,True.intro⟩

theorem prime96442061 : Nat.Prime 96442061 := by
  apply prime_of_checked 96442061 2 [2,2,5,11,13,33721] (by decide +kernel)
  · exact @power_one 96442061 2 (96442061-1) [false,false,true,true,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 96442061)^((96442061-1)/2) ≠ 1 :=
      @power_ne_one 96442061 2 ((96442061-1)/2) [false,true,true,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 96442061)^((96442061-1)/5) ≠ 1 :=
      @power_ne_one 96442061 2 ((96442061-1)/5) [false,false,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 96442061)^((96442061-1)/11) ≠ 1 :=
      @power_ne_one 96442061 2 ((96442061-1)/11) [false,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 96442061)^((96442061-1)/13) ≠ 1 :=
      @power_ne_one 96442061 2 ((96442061-1)/13) [false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h33721 : (2 : ZMod 96442061)^((96442061-1)/33721) ≠ 1 :=
      @power_ne_one 96442061 2 ((96442061-1)/33721) [false,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime13,h13,prime33721,h33721,True.intro⟩

theorem prime110962877 : Nat.Prime 110962877 := by
  apply prime_of_checked 110962877 3 [2,2,17,43,137,277] (by decide +kernel)
  · exact @power_one 110962877 3 (110962877-1) [false,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 110962877)^((110962877-1)/2) ≠ 1 :=
      @power_ne_one 110962877 3 ((110962877-1)/2) [false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 110962877)^((110962877-1)/17) ≠ 1 :=
      @power_ne_one 110962877 3 ((110962877-1)/17) [false,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 110962877)^((110962877-1)/43) ≠ 1 :=
      @power_ne_one 110962877 3 ((110962877-1)/43) [false,false,true,false,true,true,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 110962877)^((110962877-1)/137) ≠ 1 :=
      @power_ne_one 110962877 3 ((110962877-1)/137) [false,false,true,true,true,false,true,true,true,true,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h277 : (3 : ZMod 110962877)^((110962877-1)/277) ≠ 1 :=
      @power_ne_one 110962877 3 ((110962877-1)/277) [false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime17,h17,prime43,h43,prime137,h137,prime277,h277,True.intro⟩

theorem prime196933469 : Nat.Prime 196933469 := by
  apply prime_of_checked 196933469 2 [2,2,49233367] (by decide +kernel)
  · exact @power_one 196933469 2 (196933469-1) [false,false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 196933469)^((196933469-1)/2) ≠ 1 :=
      @power_ne_one 196933469 2 ((196933469-1)/2) [false,true,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h49233367 : (2 : ZMod 196933469)^((196933469-1)/49233367) ≠ 1 :=
      @power_ne_one 196933469 2 ((196933469-1)/49233367) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime49233367,h49233367,True.intro⟩

theorem prime197961469 : Nat.Prime 197961469 := by
  apply prime_of_checked 197961469 2 [2,2,3,103,160163] (by decide +kernel)
  · exact @power_one 197961469 2 (197961469-1) [false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 197961469)^((197961469-1)/2) ≠ 1 :=
      @power_ne_one 197961469 2 ((197961469-1)/2) [false,true,true,true,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 197961469)^((197961469-1)/3) ≠ 1 :=
      @power_ne_one 197961469 2 ((197961469-1)/3) [false,false,true,false,true,false,true,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (2 : ZMod 197961469)^((197961469-1)/103) ≠ 1 :=
      @power_ne_one 197961469 2 ((197961469-1)/103) [false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h160163 : (2 : ZMod 197961469)^((197961469-1)/160163) ≠ 1 :=
      @power_ne_one 197961469 2 ((197961469-1)/160163) [false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime103,h103,prime160163,h160163,True.intro⟩

theorem prime229918651 : Nat.Prime 229918651 := by
  apply prime_of_checked 229918651 3 [2,3,5,5,13,157,751] (by decide +kernel)
  · exact @power_one 229918651 3 (229918651-1) [false,true,false,true,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 229918651)^((229918651-1)/2) ≠ 1 :=
      @power_ne_one 229918651 3 ((229918651-1)/2) [true,false,true,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 229918651)^((229918651-1)/3) ≠ 1 :=
      @power_ne_one 229918651 3 ((229918651-1)/3) [false,true,true,true,true,true,false,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 229918651)^((229918651-1)/5) ≠ 1 :=
      @power_ne_one 229918651 3 ((229918651-1)/5) [false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 229918651)^((229918651-1)/13) ≠ 1 :=
      @power_ne_one 229918651 3 ((229918651-1)/13) [false,true,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (3 : ZMod 229918651)^((229918651-1)/157) ≠ 1 :=
      @power_ne_one 229918651 3 ((229918651-1)/157) [false,true,false,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h751 : (3 : ZMod 229918651)^((229918651-1)/751) ≠ 1 :=
      @power_ne_one 229918651 3 ((229918651-1)/751) [false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime13,h13,prime157,h157,prime751,h751,True.intro⟩

theorem prime438956603 : Nat.Prime 438956603 := by
  apply prime_of_checked 438956603 2 [2,7,7,4479149] (by decide +kernel)
  · exact @power_one 438956603 2 (438956603-1) [false,true,false,true,true,true,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 438956603)^((438956603-1)/2) ≠ 1 :=
      @power_ne_one 438956603 2 ((438956603-1)/2) [true,false,true,true,true,false,false,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 438956603)^((438956603-1)/7) ≠ 1 :=
      @power_ne_one 438956603 2 ((438956603-1)/7) [false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4479149 : (2 : ZMod 438956603)^((438956603-1)/4479149) ≠ 1 :=
      @power_ne_one 438956603 2 ((438956603-1)/4479149) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime4479149,h4479149,True.intro⟩

theorem prime458312161 : Nat.Prime 458312161 := by
  apply prime_of_checked 458312161 13 [2,2,2,2,2,3,5,67,14251] (by decide +kernel)
  · exact @power_one 458312161 13 (458312161-1) [false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 458312161)^((458312161-1)/2) ≠ 1 :=
      @power_ne_one 458312161 13 ((458312161-1)/2) [false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 458312161)^((458312161-1)/3) ≠ 1 :=
      @power_ne_one 458312161 13 ((458312161-1)/3) [false,false,false,false,false,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 458312161)^((458312161-1)/5) ≠ 1 :=
      @power_ne_one 458312161 13 ((458312161-1)/5) [false,false,false,false,false,true,true,false,false,false,false,true,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (13 : ZMod 458312161)^((458312161-1)/67) ≠ 1 :=
      @power_ne_one 458312161 13 ((458312161-1)/67) [false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14251 : (13 : ZMod 458312161)^((458312161-1)/14251) ≠ 1 :=
      @power_ne_one 458312161 13 ((458312161-1)/14251) [false,false,false,false,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime67,h67,prime14251,h14251,True.intro⟩

theorem prime1379511907 : Nat.Prime 1379511907 := by
  apply prime_of_checked 1379511907 3 [2,3,229918651] (by decide +kernel)
  · exact @power_one 1379511907 3 (1379511907-1) [false,true,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1379511907)^((1379511907-1)/2) ≠ 1 :=
      @power_ne_one 1379511907 3 ((1379511907-1)/2) [true,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1379511907)^((1379511907-1)/3) ≠ 1 :=
      @power_ne_one 1379511907 3 ((1379511907-1)/3) [false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h229918651 : (3 : ZMod 1379511907)^((1379511907-1)/229918651) ≠ 1 :=
      @power_ne_one 1379511907 3 ((1379511907-1)/229918651) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime229918651,h229918651,True.intro⟩

theorem prime1382563991 : Nat.Prime 1382563991 := by
  apply prime_of_checked 1382563991 14 [2,5,79,1750081] (by decide +kernel)
  · exact @power_one 1382563991 14 (1382563991-1) [false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 1382563991)^((1382563991-1)/2) ≠ 1 :=
      @power_ne_one 1382563991 14 ((1382563991-1)/2) [true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 1382563991)^((1382563991-1)/5) ≠ 1 :=
      @power_ne_one 1382563991 14 ((1382563991-1)/5) [false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (14 : ZMod 1382563991)^((1382563991-1)/79) ≠ 1 :=
      @power_ne_one 1382563991 14 ((1382563991-1)/79) [false,true,false,true,false,false,false,true,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1750081 : (14 : ZMod 1382563991)^((1382563991-1)/1750081) ≠ 1 :=
      @power_ne_one 1382563991 14 ((1382563991-1)/1750081) [false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime79,h79,prime1750081,h1750081,True.intro⟩

theorem prime1494953171 : Nat.Prime 1494953171 := by
  apply prime_of_checked 1494953171 2 [2,5,10391,14387] (by decide +kernel)
  · exact @power_one 1494953171 2 (1494953171-1) [false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 1494953171)^((1494953171-1)/2) ≠ 1 :=
      @power_ne_one 1494953171 2 ((1494953171-1)/2) [true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 1494953171)^((1494953171-1)/5) ≠ 1 :=
      @power_ne_one 1494953171 2 ((1494953171-1)/5) [false,true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10391 : (2 : ZMod 1494953171)^((1494953171-1)/10391) ≠ 1 :=
      @power_ne_one 1494953171 2 ((1494953171-1)/10391) [false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h14387 : (2 : ZMod 1494953171)^((1494953171-1)/14387) ≠ 1 :=
      @power_ne_one 1494953171 2 ((1494953171-1)/14387) [false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime10391,h10391,prime14387,h14387,True.intro⟩

theorem prime2663109049 : Nat.Prime 2663109049 := by
  apply prime_of_checked 2663109049 7 [2,2,2,3,110962877] (by decide +kernel)
  · exact @power_one 2663109049 7 (2663109049-1) [false,false,false,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 2663109049)^((2663109049-1)/2) ≠ 1 :=
      @power_ne_one 2663109049 7 ((2663109049-1)/2) [false,false,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 2663109049)^((2663109049-1)/3) ≠ 1 :=
      @power_ne_one 2663109049 7 ((2663109049-1)/3) [false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h110962877 : (7 : ZMod 2663109049)^((2663109049-1)/110962877) ≠ 1 :=
      @power_ne_one 2663109049 7 ((2663109049-1)/110962877) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime110962877,h110962877,True.intro⟩

theorem prime2666633017 : Nat.Prime 2666633017 := by
  apply prime_of_checked 2666633017 5 [2,2,2,3,5021,22129] (by decide +kernel)
  · exact @power_one 2666633017 5 (2666633017-1) [false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2666633017)^((2666633017-1)/2) ≠ 1 :=
      @power_ne_one 2666633017 5 ((2666633017-1)/2) [false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2666633017)^((2666633017-1)/3) ≠ 1 :=
      @power_ne_one 2666633017 5 ((2666633017-1)/3) [false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5021 : (5 : ZMod 2666633017)^((2666633017-1)/5021) ≠ 1 :=
      @power_ne_one 2666633017 5 ((2666633017-1)/5021) [false,false,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h22129 : (5 : ZMod 2666633017)^((2666633017-1)/22129) ≠ 1 :=
      @power_ne_one 2666633017 5 ((2666633017-1)/22129) [false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5021,h5021,prime22129,h22129,True.intro⟩

theorem prime2989906343 : Nat.Prime 2989906343 := by
  apply prime_of_checked 2989906343 5 [2,1494953171] (by decide +kernel)
  · exact @power_one 2989906343 5 (2989906343-1) [false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 2989906343)^((2989906343-1)/2) ≠ 1 :=
      @power_ne_one 2989906343 5 ((2989906343-1)/2) [true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1494953171 : (5 : ZMod 2989906343)^((2989906343-1)/1494953171) ≠ 1 :=
      @power_ne_one 2989906343 5 ((2989906343-1)/1494953171) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime1494953171,h1494953171,True.intro⟩

theorem prime3442092067 : Nat.Prime 3442092067 := by
  apply prime_of_checked 3442092067 2 [2,3,3,7,27318191] (by decide +kernel)
  · exact @power_one 3442092067 2 (3442092067-1) [false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3442092067)^((3442092067-1)/2) ≠ 1 :=
      @power_ne_one 3442092067 2 ((3442092067-1)/2) [true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3442092067)^((3442092067-1)/3) ≠ 1 :=
      @power_ne_one 3442092067 2 ((3442092067-1)/3) [false,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3442092067)^((3442092067-1)/7) ≠ 1 :=
      @power_ne_one 3442092067 2 ((3442092067-1)/7) [false,true,true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h27318191 : (2 : ZMod 3442092067)^((3442092067-1)/27318191) ≠ 1 :=
      @power_ne_one 3442092067 2 ((3442092067-1)/27318191) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime27318191,h27318191,True.intro⟩

theorem prime3487857251 : Nat.Prime 3487857251 := by
  apply prime_of_checked 3487857251 2 [2,5,5,5,71,196499] (by decide +kernel)
  · exact @power_one 3487857251 2 (3487857251-1) [false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3487857251)^((3487857251-1)/2) ≠ 1 :=
      @power_ne_one 3487857251 2 ((3487857251-1)/2) [true,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 3487857251)^((3487857251-1)/5) ≠ 1 :=
      @power_ne_one 3487857251 2 ((3487857251-1)/5) [false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 3487857251)^((3487857251-1)/71) ≠ 1 :=
      @power_ne_one 3487857251 2 ((3487857251-1)/71) [false,true,true,true,false,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h196499 : (2 : ZMod 3487857251)^((3487857251-1)/196499) ≠ 1 :=
      @power_ne_one 3487857251 2 ((3487857251-1)/196499) [false,true,true,false,true,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime71,h71,prime196499,h196499,True.intro⟩

theorem prime3487857259 : Nat.Prime 3487857259 := by
  apply prime_of_checked 3487857259 2 [2,3,17,2113,16183] (by decide +kernel)
  · exact @power_one 3487857259 2 (3487857259-1) [false,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3487857259)^((3487857259-1)/2) ≠ 1 :=
      @power_ne_one 3487857259 2 ((3487857259-1)/2) [true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3487857259)^((3487857259-1)/3) ≠ 1 :=
      @power_ne_one 3487857259 2 ((3487857259-1)/3) [false,true,true,true,false,false,true,true,false,false,false,true,false,true,false,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 3487857259)^((3487857259-1)/17) ≠ 1 :=
      @power_ne_one 3487857259 2 ((3487857259-1)/17) [false,true,false,true,false,false,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2113 : (2 : ZMod 3487857259)^((3487857259-1)/2113) ≠ 1 :=
      @power_ne_one 3487857259 2 ((3487857259-1)/2113) [false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h16183 : (2 : ZMod 3487857259)^((3487857259-1)/16183) ≠ 1 :=
      @power_ne_one 3487857259 2 ((3487857259-1)/16183) [false,true,true,false,false,true,true,true,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime2113,h2113,prime16183,h16183,True.intro⟩

theorem prime3487857283 : Nat.Prime 3487857283 := by
  apply prime_of_checked 3487857283 2 [2,3,3,7,13,313,6803] (by decide +kernel)
  · exact @power_one 3487857283 2 (3487857283-1) [false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3487857283)^((3487857283-1)/2) ≠ 1 :=
      @power_ne_one 3487857283 2 ((3487857283-1)/2) [true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3487857283)^((3487857283-1)/3) ≠ 1 :=
      @power_ne_one 3487857283 2 ((3487857283-1)/3) [false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 3487857283)^((3487857283-1)/7) ≠ 1 :=
      @power_ne_one 3487857283 2 ((3487857283-1)/7) [false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 3487857283)^((3487857283-1)/13) ≠ 1 :=
      @power_ne_one 3487857283 2 ((3487857283-1)/13) [false,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h313 : (2 : ZMod 3487857283)^((3487857283-1)/313) ≠ 1 :=
      @power_ne_one 3487857283 2 ((3487857283-1)/313) [false,true,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6803 : (2 : ZMod 3487857283)^((3487857283-1)/6803) ≠ 1 :=
      @power_ne_one 3487857283 2 ((3487857283-1)/6803) [false,true,true,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime13,h13,prime313,h313,prime6803,h6803,True.intro⟩

theorem prime4087784663 : Nat.Prime 4087784663 := by
  apply prime_of_checked 4087784663 5 [2,13,2281,68927] (by decide +kernel)
  · exact @power_one 4087784663 5 (4087784663-1) [false,true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 4087784663)^((4087784663-1)/2) ≠ 1 :=
      @power_ne_one 4087784663 5 ((4087784663-1)/2) [true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 4087784663)^((4087784663-1)/13) ≠ 1 :=
      @power_ne_one 4087784663 5 ((4087784663-1)/13) [false,true,true,true,false,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2281 : (5 : ZMod 4087784663)^((4087784663-1)/2281) ≠ 1 :=
      @power_ne_one 4087784663 5 ((4087784663-1)/2281) [false,true,true,false,false,true,true,false,false,false,false,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h68927 : (5 : ZMod 4087784663)^((4087784663-1)/68927) ≠ 1 :=
      @power_ne_one 4087784663 5 ((4087784663-1)/68927) [false,true,false,true,false,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime2281,h2281,prime68927,h68927,True.intro⟩

theorem prime4147424639 : Nat.Prime 4147424639 := by
  apply prime_of_checked 4147424639 7 [2,7,509,582013] (by decide +kernel)
  · exact @power_one 4147424639 7 (4147424639-1) [false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 4147424639)^((4147424639-1)/2) ≠ 1 :=
      @power_ne_one 4147424639 7 ((4147424639-1)/2) [true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 4147424639)^((4147424639-1)/7) ≠ 1 :=
      @power_ne_one 4147424639 7 ((4147424639-1)/7) [false,true,false,false,true,false,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h509 : (7 : ZMod 4147424639)^((4147424639-1)/509) ≠ 1 :=
      @power_ne_one 4147424639 7 ((4147424639-1)/509) [false,true,true,false,true,false,true,true,false,false,true,false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h582013 : (7 : ZMod 4147424639)^((4147424639-1)/582013) ≠ 1 :=
      @power_ne_one 4147424639 7 ((4147424639-1)/582013) [false,true,true,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime509,h509,prime582013,h582013,True.intro⟩

end A154258.ThreePrime91079
