import KernelPratt
import FourthPratt001
import FourthPratt012
import FourthPratt006
import FourthPratt002
import FourthPratt003
import FourthPratt008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_34978921 : Nat.Prime 34978921 := by
  apply prime_of_checked 34978921 11 [2,2,2,3,5,291491] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 34978921)^((34978921-1)/2)≠1 := power_ne_one [false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 34978921)^((34978921-1)/3)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 34978921)^((34978921-1)/5)≠1 := power_ne_one [false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h291491 : (11 : ZMod 34978921)^((34978921-1)/291491)≠1 := power_ne_one [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_5,h5,prime_291491,h291491,True.intro⟩

theorem prime_2860296328013 : Nat.Prime 2860296328013 := by
  apply prime_of_checked 2860296328013 2 [2,2,20443,34978921] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2860296328013)^((2860296328013-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h20443 : (2 : ZMod 2860296328013)^((2860296328013-1)/20443)≠1 := power_ne_one [false,false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h34978921 : (2 : ZMod 2860296328013)^((2860296328013-1)/34978921)≠1 := power_ne_one [false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_20443,h20443,prime_34978921,h34978921,True.intro⟩

theorem prime_7639 : Nat.Prime 7639 := by
  decide +kernel

theorem prime_9689 : Nat.Prime 9689 := by
  decide +kernel

theorem prime_2557897 : Nat.Prime 2557897 := by
  apply prime_of_checked 2557897 5 [2,2,2,3,11,9689] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2557897)^((2557897-1)/2)≠1 := power_ne_one [false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 2557897)^((2557897-1)/3)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 2557897)^((2557897-1)/11)≠1 := power_ne_one [false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9689 : (5 : ZMod 2557897)^((2557897-1)/9689)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_11,h11,prime_9689,h9689,True.intro⟩

theorem prime_179052791 : Nat.Prime 179052791 := by
  apply prime_of_checked 179052791 7 [2,5,7,2557897] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 179052791)^((179052791-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 179052791)^((179052791-1)/5)≠1 := power_ne_one [false,true,true,true,true,true,true,true,false,false,true,true,false,true,true,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 179052791)^((179052791-1)/7)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2557897 : (7 : ZMod 179052791)^((179052791-1)/2557897)≠1 := power_ne_one [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_2557897,h2557897,True.intro⟩

theorem prime_2735568540899 : Nat.Prime 2735568540899 := by
  apply prime_of_checked 2735568540899 2 [2,7639,179052791] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735568540899)^((2735568540899-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7639 : (2 : ZMod 2735568540899)^((2735568540899-1)/7639)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h179052791 : (2 : ZMod 2735568540899)^((2735568540899-1)/179052791)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7639,h7639,prime_179052791,h179052791,True.intro⟩

theorem prime_617 : Nat.Prime 617 := by
  decide +kernel

theorem prime_6763 : Nat.Prime 6763 := by
  decide +kernel

theorem prime_158565299 : Nat.Prime 158565299 := by
  apply prime_of_checked 158565299 2 [2,19,617,6763] (by decide +kernel)
  · exact power_one [false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 158565299)^((158565299-1)/2)≠1 := power_ne_one [true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 158565299)^((158565299-1)/19)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h617 : (2 : ZMod 158565299)^((158565299-1)/617)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6763 : (2 : ZMod 158565299)^((158565299-1)/6763)≠1 := power_ne_one [false,true,true,false,true,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_19,h19,prime_617,h617,prime_6763,h6763,True.intro⟩

theorem prime_2735568538349 : Nat.Prime 2735568538349 := by
  apply prime_of_checked 2735568538349 2 [2,2,19,227,158565299] (by decide +kernel)
  · exact power_one [false,false,true,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735568538349)^((2735568538349-1)/2)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 2735568538349)^((2735568538349-1)/19)≠1 := power_ne_one [false,false,true,false,false,true,true,true,false,true,true,true,true,false,false,false,true,true,true,false,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h227 : (2 : ZMod 2735568538349)^((2735568538349-1)/227)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h158565299 : (2 : ZMod 2735568538349)^((2735568538349-1)/158565299)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19,h19,prime_227,h227,prime_158565299,h158565299,True.intro⟩

theorem prime_2083 : Nat.Prime 2083 := by
  decide +kernel

theorem prime_1511 : Nat.Prime 1511 := by
  decide +kernel

theorem prime_208519 : Nat.Prime 208519 := by
  apply prime_of_checked 208519 11 [2,3,23,1511] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 208519)^((208519-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 208519)^((208519-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (11 : ZMod 208519)^((208519-1)/23)≠1 := power_ne_one [false,true,false,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1511 : (11 : ZMod 208519)^((208519-1)/1511)≠1 := power_ne_one [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_23,h23,prime_1511,h1511,True.intro⟩

theorem prime_2735505294947 : Nat.Prime 2735505294947 := by
  apply prime_of_checked 2735505294947 2 [2,47,67,2083,208519] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2735505294947)^((2735505294947-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2735505294947)^((2735505294947-1)/47)≠1 := power_ne_one [false,true,true,true,true,true,false,false,true,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,true,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 2735505294947)^((2735505294947-1)/67)≠1 := power_ne_one [false,true,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2083 : (2 : ZMod 2735505294947)^((2735505294947-1)/2083)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h208519 : (2 : ZMod 2735505294947)^((2735505294947-1)/208519)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_47,h47,prime_67,h67,prime_2083,h2083,prime_208519,h208519,True.intro⟩

theorem prime_2671 : Nat.Prime 2671 := by
  decide +kernel

theorem prime_937 : Nat.Prime 937 := by
  decide +kernel

theorem prime_61843 : Nat.Prime 61843 := by
  apply prime_of_checked 61843 2 [2,3,11,937] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 61843)^((61843-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 61843)^((61843-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 61843)^((61843-1)/11)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h937 : (2 : ZMod 61843)^((61843-1)/937)≠1 := power_ne_one [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_937,h937,True.intro⟩

theorem prime_2734433637763 : Nat.Prime 2734433637763 := by
  apply prime_of_checked 2734433637763 3 [2,3,31,89,2671,61843] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2734433637763)^((2734433637763-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2734433637763)^((2734433637763-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 2734433637763)^((2734433637763-1)/31)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 2734433637763)^((2734433637763-1)/89)≠1 := power_ne_one [false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2671 : (3 : ZMod 2734433637763)^((2734433637763-1)/2671)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61843 : (3 : ZMod 2734433637763)^((2734433637763-1)/61843)≠1 := power_ne_one [false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_31,h31,prime_89,h89,prime_2671,h2671,prime_61843,h61843,True.intro⟩

theorem prime_52631 : Nat.Prime 52631 := by
  apply prime_of_checked 52631 13 [2,5,19,277] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 52631)^((52631-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 52631)^((52631-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (13 : ZMod 52631)^((52631-1)/19)≠1 := power_ne_one [false,true,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (13 : ZMod 52631)^((52631-1)/277)≠1 := power_ne_one [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_19,h19,prime_277,h277,True.intro⟩

theorem prime_482521009 : Nat.Prime 482521009 := by
  apply prime_of_checked 482521009 7 [2,2,2,2,3,191,52631] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 482521009)^((482521009-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 482521009)^((482521009-1)/3)≠1 := power_ne_one [false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (7 : ZMod 482521009)^((482521009-1)/191)≠1 := power_ne_one [false,false,false,false,true,false,true,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h52631 : (7 : ZMod 482521009)^((482521009-1)/52631)≠1 := power_ne_one [false,false,false,false,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_191,h191,prime_52631,h52631,True.intro⟩

theorem prime_37636638703 : Nat.Prime 37636638703 := by
  apply prime_of_checked 37636638703 3 [2,3,13,482521009] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 37636638703)^((37636638703-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 37636638703)^((37636638703-1)/3)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 37636638703)^((37636638703-1)/13)≠1 := power_ne_one [false,true,true,false,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h482521009 : (3 : ZMod 37636638703)^((37636638703-1)/482521009)≠1 := power_ne_one [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_13,h13,prime_482521009,h482521009,True.intro⟩

theorem prime_2634564709211 : Nat.Prime 2634564709211 := by
  apply prime_of_checked 2634564709211 2 [2,5,7,37636638703] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2634564709211)^((2634564709211-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2634564709211)^((2634564709211-1)/5)≠1 := power_ne_one [false,true,false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2634564709211)^((2634564709211-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true,false,false,false,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37636638703 : (2 : ZMod 2634564709211)^((2634564709211-1)/37636638703)≠1 := power_ne_one [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_7,h7,prime_37636638703,h37636638703,True.intro⟩

theorem prime_4663 : Nat.Prime 4663 := by
  decide +kernel

theorem prime_2137 : Nat.Prime 2137 := by
  decide +kernel

theorem prime_115399 : Nat.Prime 115399 := by
  apply prime_of_checked 115399 3 [2,3,3,3,2137] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 115399)^((115399-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 115399)^((115399-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2137 : (3 : ZMod 115399)^((115399-1)/2137)≠1 := power_ne_one [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_2137,h2137,True.intro⟩

theorem prime_77487197329 : Nat.Prime 77487197329 := by
  apply prime_of_checked 77487197329 7 [2,2,2,2,3,3,4663,115399] (by decide +kernel)
  · exact power_one [false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 77487197329)^((77487197329-1)/2)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 77487197329)^((77487197329-1)/3)≠1 := power_ne_one [false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4663 : (7 : ZMod 77487197329)^((77487197329-1)/4663)≠1 := power_ne_one [false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h115399 : (7 : ZMod 77487197329)^((77487197329-1)/115399)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_4663,h4663,prime_115399,h115399,True.intro⟩

theorem prime_2634564709187 : Nat.Prime 2634564709187 := by
  apply prime_of_checked 2634564709187 2 [2,17,77487197329] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2634564709187)^((2634564709187-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2634564709187)^((2634564709187-1)/17)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h77487197329 : (2 : ZMod 2634564709187)^((2634564709187-1)/77487197329)≠1 := power_ne_one [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_77487197329,h77487197329,True.intro⟩

theorem prime_1439 : Nat.Prime 1439 := by
  decide +kernel

theorem prime_193 : Nat.Prime 193 := by
  decide +kernel

theorem prime_21617 : Nat.Prime 21617 := by
  apply prime_of_checked 21617 3 [2,2,2,2,7,193] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 21617)^((21617-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 21617)^((21617-1)/7)≠1 := power_ne_one [false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h193 : (3 : ZMod 21617)^((21617-1)/193)≠1 := power_ne_one [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_7,h7,prime_193,h193,True.intro⟩

theorem prime_2634564654923 : Nat.Prime 2634564654923 := by
  apply prime_of_checked 2634564654923 2 [2,17,47,53,1439,21617] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2634564654923)^((2634564654923-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2634564654923)^((2634564654923-1)/17)≠1 := power_ne_one [false,true,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2634564654923)^((2634564654923-1)/47)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 2634564654923)^((2634564654923-1)/53)≠1 := power_ne_one [false,true,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1439 : (2 : ZMod 2634564654923)^((2634564654923-1)/1439)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h21617 : (2 : ZMod 2634564654923)^((2634564654923-1)/21617)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_17,h17,prime_47,h47,prime_53,h53,prime_1439,h1439,prime_21617,h21617,True.intro⟩

theorem prime_2069 : Nat.Prime 2069 := by
  decide +kernel

theorem prime_16553 : Nat.Prime 16553 := by
  apply prime_of_checked 16553 3 [2,2,2,2069] (by decide +kernel)
  · exact power_one [false,false,false,true,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 16553)^((16553-1)/2)≠1 := power_ne_one [false,false,true,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2069 : (3 : ZMod 16553)^((16553-1)/2069)≠1 := power_ne_one [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2069,h2069,True.intro⟩

theorem prime_33107 : Nat.Prime 33107 := by
  apply prime_of_checked 33107 2 [2,16553] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 33107)^((33107-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16553 : (2 : ZMod 33107)^((33107-1)/16553)≠1 := power_ne_one [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_16553,h16553,True.intro⟩

theorem prime_5760619 : Nat.Prime 5760619 := by
  apply prime_of_checked 5760619 2 [2,3,29,33107] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 5760619)^((5760619-1)/2)≠1 := power_ne_one [true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5760619)^((5760619-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 5760619)^((5760619-1)/29)≠1 := power_ne_one [false,true,false,false,true,true,true,true,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h33107 : (2 : ZMod 5760619)^((5760619-1)/33107)≠1 := power_ne_one [false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29,h29,prime_33107,h33107,True.intro⟩

theorem prime_2633743485563 : Nat.Prime 2633743485563 := by
  apply prime_of_checked 2633743485563 2 [2,7,17,17,113,5760619] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2633743485563)^((2633743485563-1)/2)≠1 := power_ne_one [true,false,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2633743485563)^((2633743485563-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 2633743485563)^((2633743485563-1)/17)≠1 := power_ne_one [false,true,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 2633743485563)^((2633743485563-1)/113)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5760619 : (2 : ZMod 2633743485563)^((2633743485563-1)/5760619)≠1 := power_ne_one [false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_17,h17,prime_17,h17,prime_113,h113,prime_5760619,h5760619,True.intro⟩

theorem prime_18229 : Nat.Prime 18229 := by
  apply prime_of_checked 18229 2 [2,2,3,7,7,31] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 18229)^((18229-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 18229)^((18229-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 18229)^((18229-1)/7)≠1 := power_ne_one [false,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 18229)^((18229-1)/31)≠1 := power_ne_one [false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_31,h31,True.intro⟩

theorem prime_2441 : Nat.Prime 2441 := by
  decide +kernel

theorem prime_48821 : Nat.Prime 48821 := by
  apply prime_of_checked 48821 2 [2,2,5,2441] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 48821)^((48821-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 48821)^((48821-1)/5)≠1 := power_ne_one [false,false,true,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2441 : (2 : ZMod 48821)^((48821-1)/2441)≠1 := power_ne_one [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_5,h5,prime_2441,h2441,True.intro⟩

theorem prime_2628935958587 : Nat.Prime 2628935958587 := by
  apply prime_of_checked 2628935958587 2 [2,7,211,18229,48821] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2628935958587)^((2628935958587-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 2628935958587)^((2628935958587-1)/7)≠1 := power_ne_one [false,true,true,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h211 : (2 : ZMod 2628935958587)^((2628935958587-1)/211)≠1 := power_ne_one [false,true,true,true,true,false,false,true,false,true,false,true,false,false,false,true,true,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h18229 : (2 : ZMod 2628935958587)^((2628935958587-1)/18229)≠1 := power_ne_one [false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h48821 : (2 : ZMod 2628935958587)^((2628935958587-1)/48821)≠1 := power_ne_one [false,true,false,false,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_211,h211,prime_18229,h18229,prime_48821,h48821,True.intro⟩

theorem prime_383 : Nat.Prime 383 := by
  decide +kernel

theorem prime_6131 : Nat.Prime 6131 := by
  decide +kernel

end A154258.FourthWindowPrimes
