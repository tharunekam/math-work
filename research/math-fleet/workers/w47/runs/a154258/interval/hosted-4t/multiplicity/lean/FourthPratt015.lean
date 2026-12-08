import KernelPratt
import FourthPratt001
import FourthPratt002
import FourthPratt014
import FourthPratt005
import FourthPratt003
import FourthPratt010
import FourthPratt004
import FourthPratt006
import FourthPratt008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_296889945607 : Nat.Prime 296889945607 := by
  apply prime_of_checked 296889945607 5 [2,3,3,67,3863,63727] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 296889945607)^((296889945607-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 296889945607)^((296889945607-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 296889945607)^((296889945607-1)/67)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3863 : (5 : ZMod 296889945607)^((296889945607-1)/3863)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h63727 : (5 : ZMod 296889945607)^((296889945607-1)/63727)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_67,h67,prime_3863,h3863,prime_63727,h63727,True.intro⟩

theorem prime_1187559782429 : Nat.Prime 1187559782429 := by
  apply prime_of_checked 1187559782429 2 [2,2,296889945607] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1187559782429)^((1187559782429-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h296889945607 : (2 : ZMod 1187559782429)^((1187559782429-1)/296889945607)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_296889945607,h296889945607,True.intro⟩

theorem prime_120833 : Nat.Prime 120833 := by
  apply prime_of_checked 120833 3 [2,2,2,2,2,2,2,2,2,2,2,59] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 120833)^((120833-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 120833)^((120833-1)/59)≠1 := power_ne_one [false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_59,h59,True.intro⟩

theorem prime_11642742883 : Nat.Prime 11642742883 := by
  apply prime_of_checked 11642742883 2 [2,3,3,53,101,120833] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11642742883)^((11642742883-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 11642742883)^((11642742883-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 11642742883)^((11642742883-1)/53)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 11642742883)^((11642742883-1)/101)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h120833 : (2 : ZMod 11642742883)^((11642742883-1)/120833)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_53,h53,prime_101,h101,prime_120833,h120833,True.intro⟩

theorem prime_1187559774067 : Nat.Prime 1187559774067 := by
  apply prime_of_checked 1187559774067 2 [2,3,17,11642742883] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1187559774067)^((1187559774067-1)/2)≠1 := power_ne_one [true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 1187559774067)^((1187559774067-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 1187559774067)^((1187559774067-1)/17)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11642742883 : (2 : ZMod 1187559774067)^((1187559774067-1)/11642742883)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_11642742883,h11642742883,True.intro⟩

theorem prime_1069 : Nat.Prime 1069 := by
  decide +kernel

theorem prime_1741 : Nat.Prime 1741 := by
  decide +kernel

theorem prime_1072457 : Nat.Prime 1072457 := by
  apply prime_of_checked 1072457 3 [2,2,2,7,11,1741] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1072457)^((1072457-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 1072457)^((1072457-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 1072457)^((1072457-1)/11)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1741 : (3 : ZMod 1072457)^((1072457-1)/1741)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_11,h11,prime_1741,h1741,True.intro⟩

theorem prime_495269222257 : Nat.Prime 495269222257 := by
  apply prime_of_checked 495269222257 5 [2,2,2,2,3,3,3,1069,1072457] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 495269222257)^((495269222257-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 495269222257)^((495269222257-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1069 : (5 : ZMod 495269222257)^((495269222257-1)/1069)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1072457 : (5 : ZMod 495269222257)^((495269222257-1)/1072457)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_1069,h1069,prime_1072457,h1072457,True.intro⟩

theorem prime_495149408497 : Nat.Prime 495149408497 := by
  apply prime_of_checked 495149408497 11 [2,2,2,2,3,3,19,23,23,313,1093] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 495149408497)^((495149408497-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 495149408497)^((495149408497-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 495149408497)^((495149408497-1)/19)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 495149408497)^((495149408497-1)/23)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (11 : ZMod 495149408497)^((495149408497-1)/313)≠1 := power_ne_one [false,false,false,false,true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1093 : (11 : ZMod 495149408497)^((495149408497-1)/1093)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_19,h19,prime_23,h23,prime_23,h23,prime_313,h313,prime_1093,h1093,True.intro⟩

theorem prime_6053 : Nat.Prime 6053 := by
  decide +kernel

theorem prime_12107 : Nat.Prime 12107 := by
  apply prime_of_checked 12107 2 [2,6053] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12107)^((12107-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6053 : (2 : ZMod 12107)^((12107-1)/6053)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_6053,h6053,True.intro⟩

theorem prime_72643 : Nat.Prime 72643 := by
  apply prime_of_checked 72643 2 [2,3,12107] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 72643)^((72643-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 72643)^((72643-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12107 : (2 : ZMod 72643)^((72643-1)/12107)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_12107,h12107,True.intro⟩

theorem prime_435859 : Nat.Prime 435859 := by
  apply prime_of_checked 435859 3 [2,3,72643] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 435859)^((435859-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 435859)^((435859-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h72643 : (3 : ZMod 435859)^((435859-1)/72643)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_72643,h72643,True.intro⟩

theorem prime_107142859381 : Nat.Prime 107142859381 := by
  apply prime_of_checked 107142859381 2 [2,2,3,5,17,241,435859] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 107142859381)^((107142859381-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 107142859381)^((107142859381-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 107142859381)^((107142859381-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 107142859381)^((107142859381-1)/17)≠1 := power_ne_one [false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 107142859381)^((107142859381-1)/241)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h435859 : (2 : ZMod 107142859381)^((107142859381-1)/435859)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_17,h17,prime_241,h241,prime_435859,h435859,True.intro⟩

theorem prime_3000000062669 : Nat.Prime 3000000062669 := by
  apply prime_of_checked 3000000062669 3 [2,2,7,107142859381] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000062669)^((3000000062669-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 3000000062669)^((3000000062669-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107142859381 : (3 : ZMod 3000000062669)^((3000000062669-1)/107142859381)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_107142859381,h107142859381,True.intro⟩

theorem prime_4243 : Nat.Prime 4243 := by
  decide +kernel

theorem prime_218531473 : Nat.Prime 218531473 := by
  apply prime_of_checked 218531473 7 [2,2,2,2,3,29,37,4243] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 218531473)^((218531473-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 218531473)^((218531473-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 218531473)^((218531473-1)/29)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 218531473)^((218531473-1)/37)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4243 : (7 : ZMod 218531473)^((218531473-1)/4243)≠1 := power_ne_one [false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_29,h29,prime_37,h37,prime_4243,h4243,True.intro⟩

theorem prime_11363636597 : Nat.Prime 11363636597 := by
  apply prime_of_checked 11363636597 2 [2,2,13,218531473] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 11363636597)^((11363636597-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 11363636597)^((11363636597-1)/13)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h218531473 : (2 : ZMod 11363636597)^((11363636597-1)/218531473)≠1 := power_ne_one [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_13,h13,prime_218531473,h218531473,True.intro⟩

theorem prime_3000000061609 : Nat.Prime 3000000061609 := by
  apply prime_of_checked 3000000061609 7 [2,2,2,3,11,11363636597] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 3000000061609)^((3000000061609-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 3000000061609)^((3000000061609-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 3000000061609)^((3000000061609-1)/11)≠1 := power_ne_one [false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11363636597 : (7 : ZMod 3000000061609)^((3000000061609-1)/11363636597)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_11363636597,h11363636597,True.intro⟩

theorem prime_1117 : Nat.Prime 1117 := by
  decide +kernel

theorem prime_1429 : Nat.Prime 1429 := by
  decide +kernel

theorem prime_335720687 : Nat.Prime 335720687 := by
  apply prime_of_checked 335720687 5 [2,7,97,173,1429] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 335720687)^((335720687-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 335720687)^((335720687-1)/7)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (5 : ZMod 335720687)^((335720687-1)/97)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h173 : (5 : ZMod 335720687)^((335720687-1)/173)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1429 : (5 : ZMod 335720687)^((335720687-1)/1429)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_97,h97,prime_173,h173,prime_1429,h1429,True.intro⟩

theorem prime_3000000059033 : Nat.Prime 3000000059033 := by
  apply prime_of_checked 3000000059033 3 [2,2,2,1117,335720687] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000059033)^((3000000059033-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1117 : (3 : ZMod 3000000059033)^((3000000059033-1)/1117)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h335720687 : (3 : ZMod 3000000059033)^((3000000059033-1)/335720687)≠1 := power_ne_one [false,false,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_1117,h1117,prime_335720687,h335720687,True.intro⟩

theorem prime_9677 : Nat.Prime 9677 := by
  decide +kernel

theorem prime_23437500461 : Nat.Prime 23437500461 := by
  apply prime_of_checked 23437500461 3 [2,2,5,11,101,109,9677] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 23437500461)^((23437500461-1)/2)≠1 := power_ne_one [false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 23437500461)^((23437500461-1)/5)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 23437500461)^((23437500461-1)/11)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (3 : ZMod 23437500461)^((23437500461-1)/101)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 23437500461)^((23437500461-1)/109)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h9677 : (3 : ZMod 23437500461)^((23437500461-1)/9677)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_11,h11,prime_101,h101,prime_109,h109,prime_9677,h9677,True.intro⟩

theorem prime_3000000059009 : Nat.Prime 3000000059009 := by
  apply prime_of_checked 3000000059009 3 [2,2,2,2,2,2,2,23437500461] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 3000000059009)^((3000000059009-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23437500461 : (3 : ZMod 3000000059009)^((3000000059009-1)/23437500461)≠1 := power_ne_one [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_23437500461,h23437500461,True.intro⟩

theorem prime_192931 : Nat.Prime 192931 := by
  apply prime_of_checked 192931 3 [2,3,5,59,109] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 192931)^((192931-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 192931)^((192931-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 192931)^((192931-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 192931)^((192931-1)/59)≠1 := power_ne_one [false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (3 : ZMod 192931)^((192931-1)/109)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_59,h59,prime_109,h109,True.intro⟩

theorem prime_16977929 : Nat.Prime 16977929 := by
  apply prime_of_checked 16977929 6 [2,2,2,11,192931] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 16977929)^((16977929-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 16977929)^((16977929-1)/11)≠1 := power_ne_one [false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h192931 : (6 : ZMod 16977929)^((16977929-1)/192931)≠1 := power_ne_one [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_192931,h192931,True.intro⟩

theorem prime_500000009051 : Nat.Prime 500000009051 := by
  apply prime_of_checked 500000009051 2 [2,5,5,19,31,16977929] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 500000009051)^((500000009051-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 500000009051)^((500000009051-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 500000009051)^((500000009051-1)/19)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 500000009051)^((500000009051-1)/31)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16977929 : (2 : ZMod 500000009051)^((500000009051-1)/16977929)≠1 := power_ne_one [false,true,false,true,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_19,h19,prime_31,h31,prime_16977929,h16977929,True.intro⟩

theorem prime_3000000054307 : Nat.Prime 3000000054307 := by
  apply prime_of_checked 3000000054307 2 [2,3,500000009051] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3000000054307)^((3000000054307-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 3000000054307)^((3000000054307-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h500000009051 : (2 : ZMod 3000000054307)^((3000000054307-1)/500000009051)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_500000009051,h500000009051,True.intro⟩

theorem prime_23057 : Nat.Prime 23057 := by
  apply prime_of_checked 23057 5 [2,2,2,2,11,131] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 23057)^((23057-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 23057)^((23057-1)/11)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 23057)^((23057-1)/131)≠1 := power_ne_one [false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_131,h131,True.intro⟩

theorem prime_221762227 : Nat.Prime 221762227 := by
  apply prime_of_checked 221762227 2 [2,3,7,229,23057] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 221762227)^((221762227-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 221762227)^((221762227-1)/3)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 221762227)^((221762227-1)/7)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 221762227)^((221762227-1)/229)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23057 : (2 : ZMod 221762227)^((221762227-1)/23057)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_229,h229,prime_23057,h23057,True.intro⟩

end A154258.FourthWindowPrimes
