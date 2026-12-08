import KernelPratt
import FourthPratt001
import FourthPratt004
import FourthPratt003
import FourthPratt047
import FourthPratt005
import FourthPratt002
import FourthPratt006
import FourthPratt032

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999978139331 : Nat.Prime 2999978139331 := by
  apply prime_of_checked 2999978139331 2 [2,3,3,5,71,257,1826771] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999978139331)^((2999978139331-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999978139331)^((2999978139331-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999978139331)^((2999978139331-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 2999978139331)^((2999978139331-1)/71)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h257 : (2 : ZMod 2999978139331)^((2999978139331-1)/257)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1826771 : (2 : ZMod 2999978139331)^((2999978139331-1)/1826771)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_5,h5,prime_71,h71,prime_257,h257,prime_1826771,h1826771,True.intro⟩

theorem prime_15907 : Nat.Prime 15907 := by
  apply prime_of_checked 15907 2 [2,3,11,241] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 15907)^((15907-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 15907)^((15907-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 15907)^((15907-1)/11)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 15907)^((15907-1)/241)≠1 := power_ne_one [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_241,h241,True.intro⟩

theorem prime_205441 : Nat.Prime 205441 := by
  apply prime_of_checked 205441 13 [2,2,2,2,2,2,2,3,5,107] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 205441)^((205441-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 205441)^((205441-1)/3)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 205441)^((205441-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (13 : ZMod 205441)^((205441-1)/107)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_107,h107,True.intro⟩

theorem prime_2999978088067 : Nat.Prime 2999978088067 := by
  apply prime_of_checked 2999978088067 5 [2,3,3,3,17,15907,205441] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999978088067)^((2999978088067-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,false,false,false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999978088067)^((2999978088067-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 2999978088067)^((2999978088067-1)/17)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15907 : (5 : ZMod 2999978088067)^((2999978088067-1)/15907)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h205441 : (5 : ZMod 2999978088067)^((2999978088067-1)/205441)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_17,h17,prime_15907,h15907,prime_205441,h205441,True.intro⟩

theorem prime_9679 : Nat.Prime 9679 := by
  decide +kernel

theorem prime_30604999 : Nat.Prime 30604999 := by
  apply prime_of_checked 30604999 6 [2,3,17,31,9679] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 30604999)^((30604999-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 30604999)^((30604999-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 30604999)^((30604999-1)/17)≠1 := power_ne_one [false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (6 : ZMod 30604999)^((30604999-1)/31)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9679 : (6 : ZMod 30604999)^((30604999-1)/9679)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_31,h31,prime_9679,h9679,True.intro⟩

theorem prime_2999963211979 : Nat.Prime 2999963211979 := by
  apply prime_of_checked 2999963211979 3 [2,3,17,31,31,30604999] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999963211979)^((2999963211979-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999963211979)^((2999963211979-1)/3)≠1 := power_ne_one [false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2999963211979)^((2999963211979-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 2999963211979)^((2999963211979-1)/31)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h30604999 : (3 : ZMod 2999963211979)^((2999963211979-1)/30604999)≠1 := power_ne_one [false,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_31,h31,prime_31,h31,prime_30604999,h30604999,True.intro⟩

theorem prime_381569 : Nat.Prime 381569 := by
  apply prime_of_checked 381569 3 [2,2,2,2,2,2,2,11,271] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 381569)^((381569-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 381569)^((381569-1)/11)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (3 : ZMod 381569)^((381569-1)/271)≠1 := power_ne_one [false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_271,h271,True.intro⟩

theorem prime_609747263 : Nat.Prime 609747263 := by
  apply prime_of_checked 609747263 10 [2,17,47,381569] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 609747263)^((609747263-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 609747263)^((609747263-1)/17)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (10 : ZMod 609747263)^((609747263-1)/47)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h381569 : (10 : ZMod 609747263)^((609747263-1)/381569)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_47,h47,prime_381569,h381569,True.intro⟩

theorem prime_2999956533961 : Nat.Prime 2999956533961 := by
  apply prime_of_checked 2999956533961 23 [2,2,2,3,5,41,609747263] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (23 : ZMod 2999956533961)^((2999956533961-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (23 : ZMod 2999956533961)^((2999956533961-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (23 : ZMod 2999956533961)^((2999956533961-1)/5)≠1 := power_ne_one [false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (23 : ZMod 2999956533961)^((2999956533961-1)/41)≠1 := power_ne_one [false,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h609747263 : (23 : ZMod 2999956533961)^((2999956533961-1)/609747263)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_41,h41,prime_609747263,h609747263,True.intro⟩

theorem prime_3307 : Nat.Prime 3307 := by
  decide +kernel

theorem prime_7717 : Nat.Prime 7717 := by
  decide +kernel

theorem prime_956909 : Nat.Prime 956909 := by
  apply prime_of_checked 956909 2 [2,2,31,7717] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 956909)^((956909-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 956909)^((956909-1)/31)≠1 := power_ne_one [false,false,true,false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7717 : (2 : ZMod 956909)^((956909-1)/7717)≠1 := power_ne_one [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_31,h31,prime_7717,h7717,True.intro⟩

theorem prime_1913819 : Nat.Prime 1913819 := by
  apply prime_of_checked 1913819 2 [2,956909] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 1913819)^((1913819-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h956909 : (2 : ZMod 1913819)^((1913819-1)/956909)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_956909,h956909,True.intro⟩

theorem prime_2999945731243 : Nat.Prime 2999945731243 := by
  apply prime_of_checked 2999945731243 3 [2,3,79,3307,1913819] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999945731243)^((2999945731243-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,true,false,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999945731243)^((2999945731243-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 2999945731243)^((2999945731243-1)/79)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3307 : (3 : ZMod 2999945731243)^((2999945731243-1)/3307)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1913819 : (3 : ZMod 2999945731243)^((2999945731243-1)/1913819)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_79,h79,prime_3307,h3307,prime_1913819,h1913819,True.intro⟩

theorem prime_5231 : Nat.Prime 5231 := by
  decide +kernel

theorem prime_10463 : Nat.Prime 10463 := by
  apply prime_of_checked 10463 5 [2,5231] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 10463)^((10463-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5231 : (5 : ZMod 10463)^((10463-1)/5231)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5231,h5231,True.intro⟩

theorem prime_11363257447 : Nat.Prime 11363257447 := by
  apply prime_of_checked 11363257447 3 [2,3,317,571,10463] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 11363257447)^((11363257447-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 11363257447)^((11363257447-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h317 : (3 : ZMod 11363257447)^((11363257447-1)/317)≠1 := power_ne_one [false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h571 : (3 : ZMod 11363257447)^((11363257447-1)/571)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10463 : (3 : ZMod 11363257447)^((11363257447-1)/10463)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_317,h317,prime_571,h571,prime_10463,h10463,True.intro⟩

theorem prime_2999899966009 : Nat.Prime 2999899966009 := by
  apply prime_of_checked 2999899966009 13 [2,2,2,3,11,11363257447] (by decide +kernel)
  · exact power_one [false,false,false,true,true,true,false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2999899966009)^((2999899966009-1)/2)≠1 := power_ne_one [false,false,true,true,true,false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 2999899966009)^((2999899966009-1)/3)≠1 := power_ne_one [false,false,false,true,false,true,true,false,true,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 2999899966009)^((2999899966009-1)/11)≠1 := power_ne_one [false,false,false,true,false,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11363257447 : (13 : ZMod 2999899966009)^((2999899966009-1)/11363257447)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_11363257447,h11363257447,True.intro⟩

theorem prime_251 : Nat.Prime 251 := by
  decide +kernel

theorem prime_1381 : Nat.Prime 1381 := by
  decide +kernel

theorem prime_3378265727 : Nat.Prime 3378265727 := by
  apply prime_of_checked 3378265727 5 [2,11,251,443,1381] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 3378265727)^((3378265727-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 3378265727)^((3378265727-1)/11)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h251 : (5 : ZMod 3378265727)^((3378265727-1)/251)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h443 : (5 : ZMod 3378265727)^((3378265727-1)/443)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1381 : (5 : ZMod 3378265727)^((3378265727-1)/1381)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_251,h251,prime_443,h443,prime_1381,h1381,True.intro⟩

theorem prime_2999899965577 : Nat.Prime 2999899965577 := by
  apply prime_of_checked 2999899965577 5 [2,2,2,3,37,3378265727] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999899965577)^((2999899965577-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2999899965577)^((2999899965577-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 2999899965577)^((2999899965577-1)/37)≠1 := power_ne_one [false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3378265727 : (5 : ZMod 2999899965577)^((2999899965577-1)/3378265727)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_37,h37,prime_3378265727,h3378265727,True.intro⟩

theorem prime_57778057 : Nat.Prime 57778057 := by
  apply prime_of_checked 57778057 5 [2,2,2,3,3,3,7,7,53,103] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 57778057)^((57778057-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 57778057)^((57778057-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 57778057)^((57778057-1)/7)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,true,false,false,true,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 57778057)^((57778057-1)/53)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 57778057)^((57778057-1)/103)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_7,h7,prime_7,h7,prime_53,h53,prime_103,h103,True.intro⟩

theorem prime_5084469017 : Nat.Prime 5084469017 := by
  apply prime_of_checked 5084469017 3 [2,2,2,11,57778057] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 5084469017)^((5084469017-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 5084469017)^((5084469017-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h57778057 : (3 : ZMod 5084469017)^((5084469017-1)/57778057)≠1 := power_ne_one [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_57778057,h57778057,True.intro⟩

theorem prime_2999836720031 : Nat.Prime 2999836720031 := by
  apply prime_of_checked 2999836720031 7 [2,5,59,5084469017] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2999836720031)^((2999836720031-1)/2)≠1 := power_ne_one [true,true,true,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 2999836720031)^((2999836720031-1)/5)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 2999836720031)^((2999836720031-1)/59)≠1 := power_ne_one [false,true,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5084469017 : (7 : ZMod 2999836720031)^((2999836720031-1)/5084469017)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_59,h59,prime_5084469017,h5084469017,True.intro⟩

theorem prime_5791 : Nat.Prime 5791 := by
  decide +kernel

theorem prime_37618337 : Nat.Prime 37618337 := by
  apply prime_of_checked 37618337 3 [2,2,2,2,2,7,29,5791] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 37618337)^((37618337-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 37618337)^((37618337-1)/7)≠1 := power_ne_one [false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 37618337)^((37618337-1)/29)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5791 : (3 : ZMod 37618337)^((37618337-1)/5791)≠1 := power_ne_one [false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_29,h29,prime_5791,h5791,True.intro⟩

theorem prime_214274047553 : Nat.Prime 214274047553 := by
  apply prime_of_checked 214274047553 3 [2,2,2,2,2,2,89,37618337] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 214274047553)^((214274047553-1)/2)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 214274047553)^((214274047553-1)/89)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37618337 : (3 : ZMod 214274047553)^((214274047553-1)/37618337)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_89,h89,prime_37618337,h37618337,True.intro⟩

theorem prime_2999836665743 : Nat.Prime 2999836665743 := by
  apply prime_of_checked 2999836665743 5 [2,7,214274047553] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,true,true,true,true,false,false,true,true,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2999836665743)^((2999836665743-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,true,true,true,true,false,false,true,true,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2999836665743)^((2999836665743-1)/7)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h214274047553 : (5 : ZMod 2999836665743)^((2999836665743-1)/214274047553)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_214274047553,h214274047553,True.intro⟩

theorem prime_26731 : Nat.Prime 26731 := by
  apply prime_of_checked 26731 3 [2,3,3,3,3,3,5,11] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 26731)^((26731-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 26731)^((26731-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 26731)^((26731-1)/5)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 26731)^((26731-1)/11)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_11,h11,True.intro⟩

theorem prime_160387 : Nat.Prime 160387 := by
  apply prime_of_checked 160387 2 [2,3,26731] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 160387)^((160387-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 160387)^((160387-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26731 : (2 : ZMod 160387)^((160387-1)/26731)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_26731,h26731,True.intro⟩

theorem prime_42342169 : Nat.Prime 42342169 := by
  apply prime_of_checked 42342169 17 [2,2,2,3,11,160387] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 42342169)^((42342169-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 42342169)^((42342169-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (17 : ZMod 42342169)^((42342169-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,true,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h160387 : (17 : ZMod 42342169)^((42342169-1)/160387)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_160387,h160387,True.intro⟩

end A154258.FourthWindowPrimes
