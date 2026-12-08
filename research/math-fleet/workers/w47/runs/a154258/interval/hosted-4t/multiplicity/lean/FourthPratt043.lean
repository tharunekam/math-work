import KernelPratt
import FourthPratt001
import FourthPratt042
import FourthPratt005
import FourthPratt003
import FourthPratt027
import FourthPratt024
import FourthPratt018
import FourthPratt009
import FourthPratt037
import FourthPratt017
import FourthPratt006
import FourthPratt012
import FourthPratt004
import FourthPratt023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_3000001036601 : Nat.Prime 3000001036601 := by
  apply prime_of_checked 3000001036601 3 [2,2,2,5,5,19,789473957] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000001036601)^((3000001036601-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 3000001036601)^((3000001036601-1)/5)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 3000001036601)^((3000001036601-1)/19)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h789473957 : (3 : ZMod 3000001036601)^((3000001036601-1)/789473957)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_19,h19,prime_789473957,h789473957,True.intro⟩

theorem prime_87539 : Nat.Prime 87539 := by
  apply prime_of_checked 87539 2 [2,11,23,173] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 87539)^((87539-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 87539)^((87539-1)/11)≠1 := power_ne_one [false,true,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 87539)^((87539-1)/23)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 87539)^((87539-1)/173)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_23,h23,prime_173,h173,True.intro⟩

theorem prime_175079 : Nat.Prime 175079 := by
  apply prime_of_checked 175079 7 [2,87539] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 175079)^((175079-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h87539 : (7 : ZMod 175079)^((175079-1)/87539)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_87539,h87539,True.intro⟩

theorem prime_2999883772183 : Nat.Prime 2999883772183 := by
  apply prime_of_checked 2999883772183 3 [2,3,11,89,2917,175079] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999883772183)^((2999883772183-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999883772183)^((2999883772183-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 2999883772183)^((2999883772183-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 2999883772183)^((2999883772183-1)/89)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2917 : (3 : ZMod 2999883772183)^((2999883772183-1)/2917)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h175079 : (3 : ZMod 2999883772183)^((2999883772183-1)/175079)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_89,h89,prime_2917,h2917,prime_175079,h175079,True.intro⟩

theorem prime_166741 : Nat.Prime 166741 := by
  apply prime_of_checked 166741 2 [2,2,3,5,7,397] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 166741)^((166741-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 166741)^((166741-1)/3)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 166741)^((166741-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 166741)^((166741-1)/7)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h397 : (2 : ZMod 166741)^((166741-1)/397)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_7,h7,prime_397,h397,True.intro⟩

theorem prime_4668749 : Nat.Prime 4668749 := by
  apply prime_of_checked 4668749 2 [2,2,7,166741] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 4668749)^((4668749-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 4668749)^((4668749-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h166741 : (2 : ZMod 4668749)^((4668749-1)/166741)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_166741,h166741,True.intro⟩

theorem prime_39469604047 : Nat.Prime 39469604047 := by
  apply prime_of_checked 39469604047 3 [2,3,1409,4668749] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 39469604047)^((39469604047-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 39469604047)^((39469604047-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1409 : (3 : ZMod 39469604047)^((39469604047-1)/1409)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4668749 : (3 : ZMod 39469604047)^((39469604047-1)/4668749)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1409,h1409,prime_4668749,h4668749,True.intro⟩

theorem prime_2999689907573 : Nat.Prime 2999689907573 := by
  apply prime_of_checked 2999689907573 2 [2,2,19,39469604047] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999689907573)^((2999689907573-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2999689907573)^((2999689907573-1)/19)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39469604047 : (2 : ZMod 2999689907573)^((2999689907573-1)/39469604047)≠1 := power_ne_one [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_39469604047,h39469604047,True.intro⟩

theorem prime_2999256413141 : Nat.Prime 2999256413141 := by
  apply prime_of_checked 2999256413141 2 [2,2,5,13,59,89,263,8353] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999256413141)^((2999256413141-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999256413141)^((2999256413141-1)/5)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 2999256413141)^((2999256413141-1)/13)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2999256413141)^((2999256413141-1)/59)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 2999256413141)^((2999256413141-1)/89)≠1 := power_ne_one [false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (2 : ZMod 2999256413141)^((2999256413141-1)/263)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8353 : (2 : ZMod 2999256413141)^((2999256413141-1)/8353)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_13,h13,prime_59,h59,prime_89,h89,prime_263,h263,prime_8353,h8353,True.intro⟩

theorem prime_17203 : Nat.Prime 17203 := by
  apply prime_of_checked 17203 2 [2,3,47,61] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 17203)^((17203-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 17203)^((17203-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 17203)^((17203-1)/47)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 17203)^((17203-1)/61)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_47,h47,prime_61,h61,True.intro⟩

theorem prime_516091 : Nat.Prime 516091 := by
  apply prime_of_checked 516091 2 [2,3,5,17203] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 516091)^((516091-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 516091)^((516091-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 516091)^((516091-1)/5)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17203 : (2 : ZMod 516091)^((516091-1)/17203)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_17203,h17203,True.intro⟩

theorem prime_317912057 : Nat.Prime 317912057 := by
  apply prime_of_checked 317912057 3 [2,2,2,7,11,516091] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 317912057)^((317912057-1)/2)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 317912057)^((317912057-1)/7)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 317912057)^((317912057-1)/11)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h516091 : (3 : ZMod 317912057)^((317912057-1)/516091)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_11,h11,prime_516091,h516091,True.intro⟩

theorem prime_2999182345739 : Nat.Prime 2999182345739 := by
  apply prime_of_checked 2999182345739 2 [2,53,89,317912057] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999182345739)^((2999182345739-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 2999182345739)^((2999182345739-1)/53)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 2999182345739)^((2999182345739-1)/89)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h317912057 : (2 : ZMod 2999182345739)^((2999182345739-1)/317912057)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_53,h53,prime_89,h89,prime_317912057,h317912057,True.intro⟩

theorem prime_385793 : Nat.Prime 385793 := by
  apply prime_of_checked 385793 3 [2,2,2,2,2,2,2,2,11,137] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 385793)^((385793-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 385793)^((385793-1)/11)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (3 : ZMod 385793)^((385793-1)/137)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_137,h137,True.intro⟩

theorem prime_771587 : Nat.Prime 771587 := by
  apply prime_of_checked 771587 2 [2,385793] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 771587)^((771587-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h385793 : (2 : ZMod 771587)^((771587-1)/385793)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_385793,h385793,True.intro⟩

theorem prime_41588539301 : Nat.Prime 41588539301 := by
  apply prime_of_checked 41588539301 2 [2,2,5,5,7,7,11,771587] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 41588539301)^((41588539301-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 41588539301)^((41588539301-1)/5)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 41588539301)^((41588539301-1)/7)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 41588539301)^((41588539301-1)/11)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h771587 : (2 : ZMod 41588539301)^((41588539301-1)/771587)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_7,h7,prime_7,h7,prime_11,h11,prime_771587,h771587,True.intro⟩

theorem prime_83177078603 : Nat.Prime 83177078603 := by
  apply prime_of_checked 83177078603 2 [2,41588539301] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 83177078603)^((83177078603-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41588539301 : (2 : ZMod 83177078603)^((83177078603-1)/41588539301)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_41588539301,h41588539301,True.intro⟩

theorem prime_2994374829709 : Nat.Prime 2994374829709 := by
  apply prime_of_checked 2994374829709 6 [2,2,3,3,83177078603] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2994374829709)^((2994374829709-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2994374829709)^((2994374829709-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83177078603 : (6 : ZMod 2994374829709)^((2994374829709-1)/83177078603)≠1 := power_ne_one [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_83177078603,h83177078603,True.intro⟩

theorem prime_6091 : Nat.Prime 6091 := by
  decide +kernel

theorem prime_865379 : Nat.Prime 865379 := by
  apply prime_of_checked 865379 2 [2,127,3407] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 865379)^((865379-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 865379)^((865379-1)/127)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3407 : (2 : ZMod 865379)^((865379-1)/3407)≠1 := power_ne_one [false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_127,h127,prime_3407,h3407,True.intro⟩

theorem prime_10542046979 : Nat.Prime 10542046979 := by
  apply prime_of_checked 10542046979 2 [2,6091,865379] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10542046979)^((10542046979-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6091 : (2 : ZMod 10542046979)^((10542046979-1)/6091)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h865379 : (2 : ZMod 10542046979)^((10542046979-1)/865379)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_6091,h6091,prime_865379,h865379,True.intro⟩

theorem prime_2993941342037 : Nat.Prime 2993941342037 := by
  apply prime_of_checked 2993941342037 2 [2,2,71,10542046979] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2993941342037)^((2993941342037-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2993941342037)^((2993941342037-1)/71)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10542046979 : (2 : ZMod 2993941342037)^((2993941342037-1)/10542046979)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_71,h71,prime_10542046979,h10542046979,True.intro⟩

theorem prime_903757 : Nat.Prime 903757 := by
  apply prime_of_checked 903757 5 [2,2,3,7,7,29,53] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 903757)^((903757-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 903757)^((903757-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 903757)^((903757-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (5 : ZMod 903757)^((903757-1)/29)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 903757)^((903757-1)/53)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_29,h29,prime_53,h53,True.intro⟩

theorem prime_4300075807 : Nat.Prime 4300075807 := by
  apply prime_of_checked 4300075807 3 [2,3,13,61,903757] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 4300075807)^((4300075807-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 4300075807)^((4300075807-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 4300075807)^((4300075807-1)/13)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 4300075807)^((4300075807-1)/61)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,true,false,false,false,true,false,true,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h903757 : (3 : ZMod 4300075807)^((4300075807-1)/903757)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_61,h61,prime_903757,h903757,True.intro⟩

theorem prime_2967052306831 : Nat.Prime 2967052306831 := by
  apply prime_of_checked 2967052306831 3 [2,3,5,23,4300075807] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2967052306831)^((2967052306831-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2967052306831)^((2967052306831-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2967052306831)^((2967052306831-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 2967052306831)^((2967052306831-1)/23)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4300075807 : (3 : ZMod 2967052306831)^((2967052306831-1)/4300075807)≠1 := power_ne_one [false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_23,h23,prime_4300075807,h4300075807,True.intro⟩

theorem prime_1613 : Nat.Prime 1613 := by
  decide +kernel

theorem prime_76597 : Nat.Prime 76597 := by
  apply prime_of_checked 76597 7 [2,2,3,13,491] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 76597)^((76597-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 76597)^((76597-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 76597)^((76597-1)/13)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h491 : (7 : ZMod 76597)^((76597-1)/491)≠1 := power_ne_one [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_13,h13,prime_491,h491,True.intro⟩

theorem prime_449318003 : Nat.Prime 449318003 := by
  apply prime_of_checked 449318003 6 [2,7,419,76597] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 449318003)^((449318003-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 449318003)^((449318003-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h419 : (6 : ZMod 449318003)^((449318003-1)/419)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h76597 : (6 : ZMod 449318003)^((449318003-1)/76597)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_419,h419,prime_76597,h76597,True.intro⟩

theorem prime_2898999755357 : Nat.Prime 2898999755357 := by
  apply prime_of_checked 2898999755357 2 [2,2,1613,449318003] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,true,false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2898999755357)^((2898999755357-1)/2)≠1 := power_ne_one [false,true,true,true,false,true,false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1613 : (2 : ZMod 2898999755357)^((2898999755357-1)/1613)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h449318003 : (2 : ZMod 2898999755357)^((2898999755357-1)/449318003)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_1613,h1613,prime_449318003,h449318003,True.intro⟩

theorem prime_9461 : Nat.Prime 9461 := by
  decide +kernel

theorem prime_75689 : Nat.Prime 75689 := by
  apply prime_of_checked 75689 3 [2,2,2,9461] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 75689)^((75689-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9461 : (3 : ZMod 75689)^((75689-1)/9461)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_9461,h9461,True.intro⟩

end A154258.FourthWindowPrimes
