import KernelPratt
import FourthPratt001
import FourthPratt004
import FourthPratt048
import FourthPratt052
import FourthPratt002
import FourthPratt029
import FourthPratt013
import FourthPratt030
import FourthPratt003
import FourthPratt009
import FourthPratt012
import FourthPratt006
import FourthPratt036
import FourthPratt007
import FourthPratt047
import FourthPratt051
import FourthPratt023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_98222865157 : Nat.Prime 98222865157 := by
  apply prime_of_checked 98222865157 2 [2,2,3,3,13,71,251,11777] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 98222865157)^((98222865157-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 98222865157)^((98222865157-1)/3)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 98222865157)^((98222865157-1)/13)≠1 := power_ne_one [false,false,true,false,true,false,false,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 98222865157)^((98222865157-1)/71)≠1 := power_ne_one [false,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h251 : (2 : ZMod 98222865157)^((98222865157-1)/251)≠1 := power_ne_one [false,false,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11777 : (2 : ZMod 98222865157)^((98222865157-1)/11777)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_13,h13,prime_71,h71,prime_251,h251,prime_11777,h11777,True.intro⟩

theorem prime_2946685954711 : Nat.Prime 2946685954711 := by
  apply prime_of_checked 2946685954711 6 [2,3,5,98222865157] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 2946685954711)^((2946685954711-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 2946685954711)^((2946685954711-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 2946685954711)^((2946685954711-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h98222865157 : (6 : ZMod 2946685954711)^((2946685954711-1)/98222865157)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_98222865157,h98222865157,True.intro⟩

theorem prime_5743 : Nat.Prime 5743 := by
  decide +kernel

theorem prime_315521 : Nat.Prime 315521 := by
  apply prime_of_checked 315521 3 [2,2,2,2,2,2,2,5,17,29] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 315521)^((315521-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 315521)^((315521-1)/5)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 315521)^((315521-1)/17)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 315521)^((315521-1)/29)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_17,h17,prime_29,h29,True.intro⟩

theorem prime_2946372329479 : Nat.Prime 2946372329479 := by
  apply prime_of_checked 2946372329479 3 [2,3,271,5743,315521] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946372329479)^((2946372329479-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2946372329479)^((2946372329479-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h271 : (3 : ZMod 2946372329479)^((2946372329479-1)/271)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5743 : (3 : ZMod 2946372329479)^((2946372329479-1)/5743)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h315521 : (3 : ZMod 2946372329479)^((2946372329479-1)/315521)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_271,h271,prime_5743,h5743,prime_315521,h315521,True.intro⟩

theorem prime_46901 : Nat.Prime 46901 := by
  apply prime_of_checked 46901 11 [2,2,5,5,7,67] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 46901)^((46901-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 46901)^((46901-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 46901)^((46901-1)/7)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (11 : ZMod 46901)^((46901-1)/67)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_5,h5,prime_7,h7,prime_67,h67,True.intro⟩

theorem prime_416762287 : Nat.Prime 416762287 := by
  apply prime_of_checked 416762287 3 [2,3,1481,46901] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 416762287)^((416762287-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 416762287)^((416762287-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1481 : (3 : ZMod 416762287)^((416762287-1)/1481)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h46901 : (3 : ZMod 416762287)^((416762287-1)/46901)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1481,h1481,prime_46901,h46901,True.intro⟩

theorem prime_39175654979 : Nat.Prime 39175654979 := by
  apply prime_of_checked 39175654979 2 [2,47,416762287] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 39175654979)^((39175654979-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 39175654979)^((39175654979-1)/47)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h416762287 : (2 : ZMod 39175654979)^((39175654979-1)/416762287)≠1 := power_ne_one [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_47,h47,prime_416762287,h416762287,True.intro⟩

theorem prime_2898998468447 : Nat.Prime 2898998468447 := by
  apply prime_of_checked 2898998468447 5 [2,37,39175654979] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2898998468447)^((2898998468447-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 2898998468447)^((2898998468447-1)/37)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39175654979 : (5 : ZMod 2898998468447)^((2898998468447-1)/39175654979)≠1 := power_ne_one [false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_37,h37,prime_39175654979,h39175654979,True.intro⟩

theorem prime_439 : Nat.Prime 439 := by
  decide +kernel

theorem prime_13007 : Nat.Prime 13007 := by
  apply prime_of_checked 13007 5 [2,7,929] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 13007)^((13007-1)/2)≠1 := power_ne_one [true,true,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 13007)^((13007-1)/7)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h929 : (5 : ZMod 13007)^((13007-1)/929)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_929,h929,True.intro⟩

theorem prime_182099 : Nat.Prime 182099 := by
  apply prime_of_checked 182099 2 [2,7,13007] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 182099)^((182099-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 182099)^((182099-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13007 : (2 : ZMod 182099)^((182099-1)/13007)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_13007,h13007,True.intro⟩

theorem prime_2185189 : Nat.Prime 2185189 := by
  apply prime_of_checked 2185189 2 [2,2,3,182099] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,true,true,true,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2185189)^((2185189-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2185189)^((2185189-1)/3)≠1 := power_ne_one [false,false,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h182099 : (2 : ZMod 2185189)^((2185189-1)/182099)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_182099,h182099,True.intro⟩

theorem prime_2898998468363 : Nat.Prime 2898998468363 := by
  apply prime_of_checked 2898998468363 2 [2,439,1511,2185189] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2898998468363)^((2898998468363-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h439 : (2 : ZMod 2898998468363)^((2898998468363-1)/439)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (2 : ZMod 2898998468363)^((2898998468363-1)/1511)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2185189 : (2 : ZMod 2898998468363)^((2898998468363-1)/2185189)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_439,h439,prime_1511,h1511,prime_2185189,h2185189,True.intro⟩

theorem prime_85703 : Nat.Prime 85703 := by
  apply prime_of_checked 85703 5 [2,73,587] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 85703)^((85703-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (5 : ZMod 85703)^((85703-1)/73)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h587 : (5 : ZMod 85703)^((85703-1)/587)≠1 := power_ne_one [false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_73,h73,prime_587,h587,True.intro⟩

theorem prime_8227489 : Nat.Prime 8227489 := by
  apply prime_of_checked 8227489 11 [2,2,2,2,2,3,85703] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 8227489)^((8227489-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8227489)^((8227489-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h85703 : (11 : ZMod 8227489)^((8227489-1)/85703)≠1 := power_ne_one [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_85703,h85703,True.intro⟩

theorem prime_2897162156549 : Nat.Prime 2897162156549 := by
  apply prime_of_checked 2897162156549 2 [2,2,11,53,151,8227489] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2897162156549)^((2897162156549-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2897162156549)^((2897162156549-1)/11)≠1 := power_ne_one [false,false,true,true,false,false,false,true,false,false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 2897162156549)^((2897162156549-1)/53)≠1 := power_ne_one [false,false,true,false,true,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (2 : ZMod 2897162156549)^((2897162156549-1)/151)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8227489 : (2 : ZMod 2897162156549)^((2897162156549-1)/8227489)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_53,h53,prime_151,h151,prime_8227489,h8227489,True.intro⟩

theorem prime_2053 : Nat.Prime 2053 := by
  decide +kernel

theorem prime_1769687 : Nat.Prime 1769687 := by
  apply prime_of_checked 1769687 5 [2,431,2053] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 1769687)^((1769687-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h431 : (5 : ZMod 1769687)^((1769687-1)/431)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2053 : (5 : ZMod 1769687)^((1769687-1)/2053)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_431,h431,prime_2053,h2053,True.intro⟩

theorem prime_1645808911 : Nat.Prime 1645808911 := by
  apply prime_of_checked 1645808911 3 [2,3,5,31,1769687] (by decide +kernel)
  · exact power_one [false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1645808911)^((1645808911-1)/2)≠1 := power_ne_one [true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 1645808911)^((1645808911-1)/3)≠1 := power_ne_one [false,true,false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1645808911)^((1645808911-1)/5)≠1 := power_ne_one [false,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true,false,true,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 1645808911)^((1645808911-1)/31)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1769687 : (3 : ZMod 1645808911)^((1645808911-1)/1769687)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_31,h31,prime_1769687,h1769687,True.intro⟩

theorem prime_2860415887319 : Nat.Prime 2860415887319 := by
  apply prime_of_checked 2860415887319 7 [2,11,79,1645808911] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2860415887319)^((2860415887319-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 2860415887319)^((2860415887319-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (7 : ZMod 2860415887319)^((2860415887319-1)/79)≠1 := power_ne_one [false,true,false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,false,false,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1645808911 : (7 : ZMod 2860415887319)^((2860415887319-1)/1645808911)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_79,h79,prime_1645808911,h1645808911,True.intro⟩

theorem prime_110597 : Nat.Prime 110597 := by
  apply prime_of_checked 110597 2 [2,2,43,643] (by decide +kernel)
  · exact power_one [false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 110597)^((110597-1)/2)≠1 := power_ne_one [false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 110597)^((110597-1)/43)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h643 : (2 : ZMod 110597)^((110597-1)/643)≠1 := power_ne_one [false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_43,h43,prime_643,h643,True.intro⟩

theorem prime_263911 : Nat.Prime 263911 := by
  apply prime_of_checked 263911 17 [2,3,5,19,463] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 263911)^((263911-1)/2)≠1 := power_ne_one [true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 263911)^((263911-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 263911)^((263911-1)/5)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (17 : ZMod 263911)^((263911-1)/19)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h463 : (17 : ZMod 263911)^((263911-1)/463)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_19,h19,prime_463,h463,True.intro⟩

theorem prime_2860400956967 : Nat.Prime 2860400956967 := by
  apply prime_of_checked 2860400956967 5 [2,7,7,110597,263911] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2860400956967)^((2860400956967-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 2860400956967)^((2860400956967-1)/7)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h110597 : (5 : ZMod 2860400956967)^((2860400956967-1)/110597)≠1 := power_ne_one [false,true,true,true,false,true,true,false,false,false,true,false,false,true,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h263911 : (5 : ZMod 2860400956967)^((2860400956967-1)/263911)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_110597,h110597,prime_263911,h263911,True.intro⟩

theorem prime_9511 : Nat.Prime 9511 := by
  decide +kernel

theorem prime_2833 : Nat.Prime 2833 := by
  decide +kernel

theorem prime_203977 : Nat.Prime 203977 := by
  apply prime_of_checked 203977 5 [2,2,2,3,3,2833] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 203977)^((203977-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 203977)^((203977-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2833 : (5 : ZMod 203977)^((203977-1)/2833)≠1 := power_ne_one [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_2833,h2833,True.intro⟩

theorem prime_2859597214079 : Nat.Prime 2859597214079 := by
  apply prime_of_checked 2859597214079 13 [2,11,67,9511,203977] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 2859597214079)^((2859597214079-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 2859597214079)^((2859597214079-1)/11)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (13 : ZMod 2859597214079)^((2859597214079-1)/67)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9511 : (13 : ZMod 2859597214079)^((2859597214079-1)/9511)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h203977 : (13 : ZMod 2859597214079)^((2859597214079-1)/203977)≠1 := power_ne_one [false,true,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_67,h67,prime_9511,h9511,prime_203977,h203977,True.intro⟩

theorem prime_2854789687103 : Nat.Prime 2854789687103 := by
  apply prime_of_checked 2854789687103 5 [2,179,1667,1999,2393] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2854789687103)^((2854789687103-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (5 : ZMod 2854789687103)^((2854789687103-1)/179)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1667 : (5 : ZMod 2854789687103)^((2854789687103-1)/1667)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1999 : (5 : ZMod 2854789687103)^((2854789687103-1)/1999)≠1 := power_ne_one [false,true,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2393 : (5 : ZMod 2854789687103)^((2854789687103-1)/2393)≠1 := power_ne_one [false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_179,h179,prime_1667,h1667,prime_1999,h1999,prime_2393,h2393,True.intro⟩

theorem prime_1291 : Nat.Prime 1291 := by
  decide +kernel

theorem prime_24793 : Nat.Prime 24793 := by
  apply prime_of_checked 24793 5 [2,2,2,3,1033] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 24793)^((24793-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 24793)^((24793-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1033 : (5 : ZMod 24793)^((24793-1)/1033)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_1033,h1033,True.intro⟩

theorem prime_11113 : Nat.Prime 11113 := by
  apply prime_of_checked 11113 13 [2,2,2,3,463] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 11113)^((11113-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 11113)^((11113-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h463 : (13 : ZMod 11113)^((11113-1)/463)≠1 := power_ne_one [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_463,h463,True.intro⟩

theorem prime_44453 : Nat.Prime 44453 := by
  apply prime_of_checked 44453 2 [2,2,11113] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 44453)^((44453-1)/2)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11113 : (2 : ZMod 44453)^((44453-1)/11113)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11113,h11113,True.intro⟩

theorem prime_2845682177279 : Nat.Prime 2845682177279 := by
  apply prime_of_checked 2845682177279 7 [2,1291,24793,44453] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 2845682177279)^((2845682177279-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1291 : (7 : ZMod 2845682177279)^((2845682177279-1)/1291)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h24793 : (7 : ZMod 2845682177279)^((2845682177279-1)/24793)≠1 := power_ne_one [false,true,true,true,false,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h44453 : (7 : ZMod 2845682177279)^((2845682177279-1)/44453)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_1291,h1291,prime_24793,h24793,prime_44453,h44453,True.intro⟩

theorem prime_607 : Nat.Prime 607 := by
  decide +kernel

theorem prime_51307 : Nat.Prime 51307 := by
  apply prime_of_checked 51307 5 [2,3,17,503] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 51307)^((51307-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 51307)^((51307-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 51307)^((51307-1)/17)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h503 : (5 : ZMod 51307)^((51307-1)/503)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_503,h503,True.intro⟩

end A154258.FourthWindowPrimes
