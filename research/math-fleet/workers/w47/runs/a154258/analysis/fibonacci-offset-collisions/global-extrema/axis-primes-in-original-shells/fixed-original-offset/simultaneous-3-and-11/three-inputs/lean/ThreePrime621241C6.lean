import Mathlib
import ThreePrime621241C5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime66593 : Nat.Prime 66593 := by
  apply prime_of_checked 66593 3 [2,2,2,2,2,2081] (by decide +kernel)
  · exact @power_one 66593 3 (66593-1) [false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 66593)^((66593-1)/2) ≠ 1 :=
      @power_ne_one 66593 3 ((66593-1)/2) [false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2081 : (3 : ZMod 66593)^((66593-1)/2081) ≠ 1 :=
      @power_ne_one 66593 3 ((66593-1)/2081) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2081,h2081,True.intro⟩

theorem prime67559 : Nat.Prime 67559 := by
  apply prime_of_checked 67559 7 [2,17,1987] (by decide +kernel)
  · exact @power_one 67559 7 (67559-1) [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 67559)^((67559-1)/2) ≠ 1 :=
      @power_ne_one 67559 7 ((67559-1)/2) [true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 67559)^((67559-1)/17) ≠ 1 :=
      @power_ne_one 67559 7 ((67559-1)/17) [false,true,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1987 : (7 : ZMod 67559)^((67559-1)/1987) ≠ 1 :=
      @power_ne_one 67559 7 ((67559-1)/1987) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime1987,h1987,True.intro⟩

theorem prime71597 : Nat.Prime 71597 := by
  apply prime_of_checked 71597 2 [2,2,7,2557] (by decide +kernel)
  · exact @power_one 71597 2 (71597-1) [false,false,true,true,false,true,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 71597)^((71597-1)/2) ≠ 1 :=
      @power_ne_one 71597 2 ((71597-1)/2) [false,true,true,false,true,false,true,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 71597)^((71597-1)/7) ≠ 1 :=
      @power_ne_one 71597 2 ((71597-1)/7) [false,false,true,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2557 : (2 : ZMod 71597)^((71597-1)/2557) ≠ 1 :=
      @power_ne_one 71597 2 ((71597-1)/2557) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime2557,h2557,True.intro⟩

theorem prime74717 : Nat.Prime 74717 := by
  apply prime_of_checked 74717 2 [2,2,18679] (by decide +kernel)
  · exact @power_one 74717 2 (74717-1) [false,false,true,true,true,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 74717)^((74717-1)/2) ≠ 1 :=
      @power_ne_one 74717 2 ((74717-1)/2) [false,true,true,true,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18679 : (2 : ZMod 74717)^((74717-1)/18679) ≠ 1 :=
      @power_ne_one 74717 2 ((74717-1)/18679) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime18679,h18679,True.intro⟩

theorem prime75079 : Nat.Prime 75079 := by
  apply prime_of_checked 75079 3 [2,3,3,43,97] (by decide +kernel)
  · exact @power_one 75079 3 (75079-1) [false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 75079)^((75079-1)/2) ≠ 1 :=
      @power_ne_one 75079 3 ((75079-1)/2) [true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 75079)^((75079-1)/3) ≠ 1 :=
      @power_ne_one 75079 3 ((75079-1)/3) [false,true,false,false,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (3 : ZMod 75079)^((75079-1)/43) ≠ 1 :=
      @power_ne_one 75079 3 ((75079-1)/43) [false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 75079)^((75079-1)/97) ≠ 1 :=
      @power_ne_one 75079 3 ((75079-1)/97) [false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime43,h43,prime97,h97,True.intro⟩

theorem prime75253 : Nat.Prime 75253 := by
  apply prime_of_checked 75253 2 [2,2,3,6271] (by decide +kernel)
  · exact @power_one 75253 2 (75253-1) [false,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 75253)^((75253-1)/2) ≠ 1 :=
      @power_ne_one 75253 2 ((75253-1)/2) [false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 75253)^((75253-1)/3) ≠ 1 :=
      @power_ne_one 75253 2 ((75253-1)/3) [false,false,true,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6271 : (2 : ZMod 75253)^((75253-1)/6271) ≠ 1 :=
      @power_ne_one 75253 2 ((75253-1)/6271) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime6271,h6271,True.intro⟩

theorem prime77687 : Nat.Prime 77687 := by
  apply prime_of_checked 77687 5 [2,7,31,179] (by decide +kernel)
  · exact @power_one 77687 5 (77687-1) [false,true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 77687)^((77687-1)/2) ≠ 1 :=
      @power_ne_one 77687 5 ((77687-1)/2) [true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 77687)^((77687-1)/7) ≠ 1 :=
      @power_ne_one 77687 5 ((77687-1)/7) [false,true,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 77687)^((77687-1)/31) ≠ 1 :=
      @power_ne_one 77687 5 ((77687-1)/31) [false,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (5 : ZMod 77687)^((77687-1)/179) ≠ 1 :=
      @power_ne_one 77687 5 ((77687-1)/179) [false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime31,h31,prime179,h179,True.intro⟩

theorem prime79687 : Nat.Prime 79687 := by
  apply prime_of_checked 79687 3 [2,3,3,19,233] (by decide +kernel)
  · exact @power_one 79687 3 (79687-1) [false,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 79687)^((79687-1)/2) ≠ 1 :=
      @power_ne_one 79687 3 ((79687-1)/2) [true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 79687)^((79687-1)/3) ≠ 1 :=
      @power_ne_one 79687 3 ((79687-1)/3) [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 79687)^((79687-1)/19) ≠ 1 :=
      @power_ne_one 79687 3 ((79687-1)/19) [false,true,false,false,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (3 : ZMod 79687)^((79687-1)/233) ≠ 1 :=
      @power_ne_one 79687 3 ((79687-1)/233) [false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime19,h19,prime233,h233,True.intro⟩

theorem prime81953 : Nat.Prime 81953 := by
  apply prime_of_checked 81953 3 [2,2,2,2,2,13,197] (by decide +kernel)
  · exact @power_one 81953 3 (81953-1) [false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 81953)^((81953-1)/2) ≠ 1 :=
      @power_ne_one 81953 3 ((81953-1)/2) [false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 81953)^((81953-1)/13) ≠ 1 :=
      @power_ne_one 81953 3 ((81953-1)/13) [false,false,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (3 : ZMod 81953)^((81953-1)/197) ≠ 1 :=
      @power_ne_one 81953 3 ((81953-1)/197) [false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime13,h13,prime197,h197,True.intro⟩

theorem prime82601 : Nat.Prime 82601 := by
  apply prime_of_checked 82601 3 [2,2,2,5,5,7,59] (by decide +kernel)
  · exact @power_one 82601 3 (82601-1) [false,false,false,true,false,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 82601)^((82601-1)/2) ≠ 1 :=
      @power_ne_one 82601 3 ((82601-1)/2) [false,false,true,false,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 82601)^((82601-1)/5) ≠ 1 :=
      @power_ne_one 82601 3 ((82601-1)/5) [false,false,false,true,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 82601)^((82601-1)/7) ≠ 1 :=
      @power_ne_one 82601 3 ((82601-1)/7) [false,false,false,true,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 82601)^((82601-1)/59) ≠ 1 :=
      @power_ne_one 82601 3 ((82601-1)/59) [false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime59,h59,True.intro⟩

theorem prime83431 : Nat.Prime 83431 := by
  apply prime_of_checked 83431 12 [2,3,3,3,3,5,103] (by decide +kernel)
  · exact @power_one 83431 12 (83431-1) [false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 83431)^((83431-1)/2) ≠ 1 :=
      @power_ne_one 83431 12 ((83431-1)/2) [true,true,false,false,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 83431)^((83431-1)/3) ≠ 1 :=
      @power_ne_one 83431 12 ((83431-1)/3) [false,true,false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 83431)^((83431-1)/5) ≠ 1 :=
      @power_ne_one 83431 12 ((83431-1)/5) [false,true,true,true,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (12 : ZMod 83431)^((83431-1)/103) ≠ 1 :=
      @power_ne_one 83431 12 ((83431-1)/103) [false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime103,h103,True.intro⟩

theorem prime92233 : Nat.Prime 92233 := by
  apply prime_of_checked 92233 5 [2,2,2,3,3,3,7,61] (by decide +kernel)
  · exact @power_one 92233 5 (92233-1) [false,false,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 92233)^((92233-1)/2) ≠ 1 :=
      @power_ne_one 92233 5 ((92233-1)/2) [false,false,true,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 92233)^((92233-1)/3) ≠ 1 :=
      @power_ne_one 92233 5 ((92233-1)/3) [false,false,false,true,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 92233)^((92233-1)/7) ≠ 1 :=
      @power_ne_one 92233 5 ((92233-1)/7) [false,false,false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 92233)^((92233-1)/61) ≠ 1 :=
      @power_ne_one 92233 5 ((92233-1)/61) [false,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime61,h61,True.intro⟩

theorem prime92237 : Nat.Prime 92237 := by
  apply prime_of_checked 92237 2 [2,2,23059] (by decide +kernel)
  · exact @power_one 92237 2 (92237-1) [false,false,true,true,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 92237)^((92237-1)/2) ≠ 1 :=
      @power_ne_one 92237 2 ((92237-1)/2) [false,true,true,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23059 : (2 : ZMod 92237)^((92237-1)/23059) ≠ 1 :=
      @power_ne_one 92237 2 ((92237-1)/23059) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime23059,h23059,True.intro⟩

theorem prime94561 : Nat.Prime 94561 := by
  apply prime_of_checked 94561 14 [2,2,2,2,2,3,5,197] (by decide +kernel)
  · exact @power_one 94561 14 (94561-1) [false,false,false,false,false,true,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 94561)^((94561-1)/2) ≠ 1 :=
      @power_ne_one 94561 14 ((94561-1)/2) [false,false,false,false,true,true,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 94561)^((94561-1)/3) ≠ 1 :=
      @power_ne_one 94561 14 ((94561-1)/3) [false,false,false,false,false,true,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 94561)^((94561-1)/5) ≠ 1 :=
      @power_ne_one 94561 14 ((94561-1)/5) [false,false,false,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h197 : (14 : ZMod 94561)^((94561-1)/197) ≠ 1 :=
      @power_ne_one 94561 14 ((94561-1)/197) [false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime197,h197,True.intro⟩

theorem prime96269 : Nat.Prime 96269 := by
  apply prime_of_checked 96269 2 [2,2,41,587] (by decide +kernel)
  · exact @power_one 96269 2 (96269-1) [false,false,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 96269)^((96269-1)/2) ≠ 1 :=
      @power_ne_one 96269 2 ((96269-1)/2) [false,true,true,false,false,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 96269)^((96269-1)/41) ≠ 1 :=
      @power_ne_one 96269 2 ((96269-1)/41) [false,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h587 : (2 : ZMod 96269)^((96269-1)/587) ≠ 1 :=
      @power_ne_one 96269 2 ((96269-1)/587) [false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime41,h41,prime587,h587,True.intro⟩

theorem prime110533 : Nat.Prime 110533 := by
  apply prime_of_checked 110533 5 [2,2,3,61,151] (by decide +kernel)
  · exact @power_one 110533 5 (110533-1) [false,false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 110533)^((110533-1)/2) ≠ 1 :=
      @power_ne_one 110533 5 ((110533-1)/2) [false,true,false,false,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 110533)^((110533-1)/3) ≠ 1 :=
      @power_ne_one 110533 5 ((110533-1)/3) [false,false,true,true,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 110533)^((110533-1)/61) ≠ 1 :=
      @power_ne_one 110533 5 ((110533-1)/61) [false,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (5 : ZMod 110533)^((110533-1)/151) ≠ 1 :=
      @power_ne_one 110533 5 ((110533-1)/151) [false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime61,h61,prime151,h151,True.intro⟩

theorem prime111611 : Nat.Prime 111611 := by
  apply prime_of_checked 111611 2 [2,5,11161] (by decide +kernel)
  · exact @power_one 111611 2 (111611-1) [false,true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 111611)^((111611-1)/2) ≠ 1 :=
      @power_ne_one 111611 2 ((111611-1)/2) [true,false,true,true,true,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 111611)^((111611-1)/5) ≠ 1 :=
      @power_ne_one 111611 2 ((111611-1)/5) [false,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11161 : (2 : ZMod 111611)^((111611-1)/11161) ≠ 1 :=
      @power_ne_one 111611 2 ((111611-1)/11161) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11161,h11161,True.intro⟩

theorem prime113051 : Nat.Prime 113051 := by
  apply prime_of_checked 113051 6 [2,5,5,7,17,19] (by decide +kernel)
  · exact @power_one 113051 6 (113051-1) [false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 113051)^((113051-1)/2) ≠ 1 :=
      @power_ne_one 113051 6 ((113051-1)/2) [true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 113051)^((113051-1)/5) ≠ 1 :=
      @power_ne_one 113051 6 ((113051-1)/5) [false,true,false,false,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 113051)^((113051-1)/7) ≠ 1 :=
      @power_ne_one 113051 6 ((113051-1)/7) [false,true,true,false,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 113051)^((113051-1)/17) ≠ 1 :=
      @power_ne_one 113051 6 ((113051-1)/17) [false,true,false,true,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 113051)^((113051-1)/19) ≠ 1 :=
      @power_ne_one 113051 6 ((113051-1)/19) [false,true,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime17,h17,prime19,h19,True.intro⟩

theorem prime142369 : Nat.Prime 142369 := by
  apply prime_of_checked 142369 11 [2,2,2,2,2,3,1483] (by decide +kernel)
  · exact @power_one 142369 11 (142369-1) [false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 142369)^((142369-1)/2) ≠ 1 :=
      @power_ne_one 142369 11 ((142369-1)/2) [false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 142369)^((142369-1)/3) ≠ 1 :=
      @power_ne_one 142369 11 ((142369-1)/3) [false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1483 : (11 : ZMod 142369)^((142369-1)/1483) ≠ 1 :=
      @power_ne_one 142369 11 ((142369-1)/1483) [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime1483,h1483,True.intro⟩

theorem prime151553 : Nat.Prime 151553 := by
  apply prime_of_checked 151553 3 [2,2,2,2,2,2,2,2,2,2,2,2,37] (by decide +kernel)
  · exact @power_one 151553 3 (151553-1) [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 151553)^((151553-1)/2) ≠ 1 :=
      @power_ne_one 151553 3 ((151553-1)/2) [false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 151553)^((151553-1)/37) ≠ 1 :=
      @power_ne_one 151553 3 ((151553-1)/37) [false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime37,h37,True.intro⟩

theorem prime156131 : Nat.Prime 156131 := by
  apply prime_of_checked 156131 2 [2,5,13,1201] (by decide +kernel)
  · exact @power_one 156131 2 (156131-1) [false,true,false,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 156131)^((156131-1)/2) ≠ 1 :=
      @power_ne_one 156131 2 ((156131-1)/2) [true,false,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 156131)^((156131-1)/5) ≠ 1 :=
      @power_ne_one 156131 2 ((156131-1)/5) [false,true,false,true,true,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 156131)^((156131-1)/13) ≠ 1 :=
      @power_ne_one 156131 2 ((156131-1)/13) [false,true,false,true,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1201 : (2 : ZMod 156131)^((156131-1)/1201) ≠ 1 :=
      @power_ne_one 156131 2 ((156131-1)/1201) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime1201,h1201,True.intro⟩

theorem prime161921 : Nat.Prime 161921 := by
  apply prime_of_checked 161921 3 [2,2,2,2,2,2,2,5,11,23] (by decide +kernel)
  · exact @power_one 161921 3 (161921-1) [false,false,false,false,false,false,false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 161921)^((161921-1)/2) ≠ 1 :=
      @power_ne_one 161921 3 ((161921-1)/2) [false,false,false,false,false,false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 161921)^((161921-1)/5) ≠ 1 :=
      @power_ne_one 161921 3 ((161921-1)/5) [false,false,false,false,false,false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 161921)^((161921-1)/11) ≠ 1 :=
      @power_ne_one 161921 3 ((161921-1)/11) [false,false,false,false,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 161921)^((161921-1)/23) ≠ 1 :=
      @power_ne_one 161921 3 ((161921-1)/23) [false,false,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime23,h23,True.intro⟩

theorem prime165173 : Nat.Prime 165173 := by
  apply prime_of_checked 165173 2 [2,2,7,17,347] (by decide +kernel)
  · exact @power_one 165173 2 (165173-1) [false,false,true,false,true,true,false,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 165173)^((165173-1)/2) ≠ 1 :=
      @power_ne_one 165173 2 ((165173-1)/2) [false,true,false,true,true,false,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 165173)^((165173-1)/7) ≠ 1 :=
      @power_ne_one 165173 2 ((165173-1)/7) [false,false,true,true,false,true,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 165173)^((165173-1)/17) ≠ 1 :=
      @power_ne_one 165173 2 ((165173-1)/17) [false,false,true,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h347 : (2 : ZMod 165173)^((165173-1)/347) ≠ 1 :=
      @power_ne_one 165173 2 ((165173-1)/347) [false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime17,h17,prime347,h347,True.intro⟩

theorem prime165203 : Nat.Prime 165203 := by
  apply prime_of_checked 165203 2 [2,82601] (by decide +kernel)
  · exact @power_one 165203 2 (165203-1) [false,true,false,false,true,false,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 165203)^((165203-1)/2) ≠ 1 :=
      @power_ne_one 165203 2 ((165203-1)/2) [true,false,false,true,false,true,false,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h82601 : (2 : ZMod 165203)^((165203-1)/82601) ≠ 1 :=
      @power_ne_one 165203 2 ((165203-1)/82601) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime82601,h82601,True.intro⟩

theorem prime186149 : Nat.Prime 186149 := by
  apply prime_of_checked 186149 2 [2,2,173,269] (by decide +kernel)
  · exact @power_one 186149 2 (186149-1) [false,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 186149)^((186149-1)/2) ≠ 1 :=
      @power_ne_one 186149 2 ((186149-1)/2) [false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 186149)^((186149-1)/173) ≠ 1 :=
      @power_ne_one 186149 2 ((186149-1)/173) [false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (2 : ZMod 186149)^((186149-1)/269) ≠ 1 :=
      @power_ne_one 186149 2 ((186149-1)/269) [false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime173,h173,prime269,h269,True.intro⟩

theorem prime189391 : Nat.Prime 189391 := by
  apply prime_of_checked 189391 6 [2,3,5,59,107] (by decide +kernel)
  · exact @power_one 189391 6 (189391-1) [false,true,true,true,false,false,true,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 189391)^((189391-1)/2) ≠ 1 :=
      @power_ne_one 189391 6 ((189391-1)/2) [true,true,true,false,false,true,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 189391)^((189391-1)/3) ≠ 1 :=
      @power_ne_one 189391 6 ((189391-1)/3) [false,true,false,true,true,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 189391)^((189391-1)/5) ≠ 1 :=
      @power_ne_one 189391 6 ((189391-1)/5) [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (6 : ZMod 189391)^((189391-1)/59) ≠ 1 :=
      @power_ne_one 189391 6 ((189391-1)/59) [false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (6 : ZMod 189391)^((189391-1)/107) ≠ 1 :=
      @power_ne_one 189391 6 ((189391-1)/107) [false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime59,h59,prime107,h107,True.intro⟩

theorem prime196751 : Nat.Prime 196751 := by
  apply prime_of_checked 196751 7 [2,5,5,5,787] (by decide +kernel)
  · exact @power_one 196751 7 (196751-1) [false,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 196751)^((196751-1)/2) ≠ 1 :=
      @power_ne_one 196751 7 ((196751-1)/2) [true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 196751)^((196751-1)/5) ≠ 1 :=
      @power_ne_one 196751 7 ((196751-1)/5) [false,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h787 : (7 : ZMod 196751)^((196751-1)/787) ≠ 1 :=
      @power_ne_one 196751 7 ((196751-1)/787) [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime787,h787,True.intro⟩

theorem prime219823 : Nat.Prime 219823 := by
  apply prime_of_checked 219823 3 [2,3,36637] (by decide +kernel)
  · exact @power_one 219823 3 (219823-1) [false,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 219823)^((219823-1)/2) ≠ 1 :=
      @power_ne_one 219823 3 ((219823-1)/2) [true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 219823)^((219823-1)/3) ≠ 1 :=
      @power_ne_one 219823 3 ((219823-1)/3) [false,true,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h36637 : (3 : ZMod 219823)^((219823-1)/36637) ≠ 1 :=
      @power_ne_one 219823 3 ((219823-1)/36637) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime36637,h36637,True.intro⟩

theorem prime248537 : Nat.Prime 248537 := by
  apply prime_of_checked 248537 3 [2,2,2,47,661] (by decide +kernel)
  · exact @power_one 248537 3 (248537-1) [false,false,false,true,true,false,true,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 248537)^((248537-1)/2) ≠ 1 :=
      @power_ne_one 248537 3 ((248537-1)/2) [false,false,true,true,false,true,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 248537)^((248537-1)/47) ≠ 1 :=
      @power_ne_one 248537 3 ((248537-1)/47) [false,false,false,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h661 : (3 : ZMod 248537)^((248537-1)/661) ≠ 1 :=
      @power_ne_one 248537 3 ((248537-1)/661) [false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime47,h47,prime661,h661,True.intro⟩

theorem prime255487 : Nat.Prime 255487 := by
  apply prime_of_checked 255487 3 [2,3,7,7,11,79] (by decide +kernel)
  · exact @power_one 255487 3 (255487-1) [false,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 255487)^((255487-1)/2) ≠ 1 :=
      @power_ne_one 255487 3 ((255487-1)/2) [true,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 255487)^((255487-1)/3) ≠ 1 :=
      @power_ne_one 255487 3 ((255487-1)/3) [false,true,false,true,false,true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 255487)^((255487-1)/7) ≠ 1 :=
      @power_ne_one 255487 3 ((255487-1)/7) [false,true,false,false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 255487)^((255487-1)/11) ≠ 1 :=
      @power_ne_one 255487 3 ((255487-1)/11) [false,true,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 255487)^((255487-1)/79) ≠ 1 :=
      @power_ne_one 255487 3 ((255487-1)/79) [false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime11,h11,prime79,h79,True.intro⟩

theorem prime279001 : Nat.Prime 279001 := by
  apply prime_of_checked 279001 13 [2,2,2,3,3,5,5,5,31] (by decide +kernel)
  · exact @power_one 279001 13 (279001-1) [false,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 279001)^((279001-1)/2) ≠ 1 :=
      @power_ne_one 279001 13 ((279001-1)/2) [false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 279001)^((279001-1)/3) ≠ 1 :=
      @power_ne_one 279001 13 ((279001-1)/3) [false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 279001)^((279001-1)/5) ≠ 1 :=
      @power_ne_one 279001 13 ((279001-1)/5) [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (13 : ZMod 279001)^((279001-1)/31) ≠ 1 :=
      @power_ne_one 279001 13 ((279001-1)/31) [false,false,false,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime5,h5,prime31,h31,True.intro⟩

theorem prime294247 : Nat.Prime 294247 := by
  apply prime_of_checked 294247 5 [2,3,3,3,5449] (by decide +kernel)
  · exact @power_one 294247 5 (294247-1) [false,true,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 294247)^((294247-1)/2) ≠ 1 :=
      @power_ne_one 294247 5 ((294247-1)/2) [true,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 294247)^((294247-1)/3) ≠ 1 :=
      @power_ne_one 294247 5 ((294247-1)/3) [false,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5449 : (5 : ZMod 294247)^((294247-1)/5449) ≠ 1 :=
      @power_ne_one 294247 5 ((294247-1)/5449) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5449,h5449,True.intro⟩

theorem prime300317 : Nat.Prime 300317 := by
  apply prime_of_checked 300317 2 [2,2,75079] (by decide +kernel)
  · exact @power_one 300317 2 (300317-1) [false,false,true,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 300317)^((300317-1)/2) ≠ 1 :=
      @power_ne_one 300317 2 ((300317-1)/2) [false,true,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h75079 : (2 : ZMod 300317)^((300317-1)/75079) ≠ 1 :=
      @power_ne_one 300317 2 ((300317-1)/75079) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime75079,h75079,True.intro⟩

theorem prime301013 : Nat.Prime 301013 := by
  apply prime_of_checked 301013 2 [2,2,75253] (by decide +kernel)
  · exact @power_one 301013 2 (301013-1) [false,false,true,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 301013)^((301013-1)/2) ≠ 1 :=
      @power_ne_one 301013 2 ((301013-1)/2) [false,true,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h75253 : (2 : ZMod 301013)^((301013-1)/75253) ≠ 1 :=
      @power_ne_one 301013 2 ((301013-1)/75253) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime75253,h75253,True.intro⟩

theorem prime318749 : Nat.Prime 318749 := by
  apply prime_of_checked 318749 2 [2,2,79687] (by decide +kernel)
  · exact @power_one 318749 2 (318749-1) [false,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 318749)^((318749-1)/2) ≠ 1 :=
      @power_ne_one 318749 2 ((318749-1)/2) [false,true,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79687 : (2 : ZMod 318749)^((318749-1)/79687) ≠ 1 :=
      @power_ne_one 318749 2 ((318749-1)/79687) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime79687,h79687,True.intro⟩

theorem prime319567 : Nat.Prime 319567 := by
  apply prime_of_checked 319567 5 [2,3,13,17,241] (by decide +kernel)
  · exact @power_one 319567 5 (319567-1) [false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 319567)^((319567-1)/2) ≠ 1 :=
      @power_ne_one 319567 5 ((319567-1)/2) [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 319567)^((319567-1)/3) ≠ 1 :=
      @power_ne_one 319567 5 ((319567-1)/3) [false,true,false,true,true,false,false,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 319567)^((319567-1)/13) ≠ 1 :=
      @power_ne_one 319567 5 ((319567-1)/13) [false,true,true,false,false,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 319567)^((319567-1)/17) ≠ 1 :=
      @power_ne_one 319567 5 ((319567-1)/17) [false,true,true,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (5 : ZMod 319567)^((319567-1)/241) ≠ 1 :=
      @power_ne_one 319567 5 ((319567-1)/241) [false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime17,h17,prime241,h241,True.intro⟩

theorem prime336227 : Nat.Prime 336227 := by
  apply prime_of_checked 336227 2 [2,11,17,29,31] (by decide +kernel)
  · exact @power_one 336227 2 (336227-1) [false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 336227)^((336227-1)/2) ≠ 1 :=
      @power_ne_one 336227 2 ((336227-1)/2) [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 336227)^((336227-1)/11) ≠ 1 :=
      @power_ne_one 336227 2 ((336227-1)/11) [false,true,true,false,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 336227)^((336227-1)/17) ≠ 1 :=
      @power_ne_one 336227 2 ((336227-1)/17) [false,true,false,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 336227)^((336227-1)/29) ≠ 1 :=
      @power_ne_one 336227 2 ((336227-1)/29) [false,true,false,true,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 336227)^((336227-1)/31) ≠ 1 :=
      @power_ne_one 336227 2 ((336227-1)/31) [false,true,true,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime17,h17,prime29,h29,prime31,h31,True.intro⟩

theorem prime339631 : Nat.Prime 339631 := by
  apply prime_of_checked 339631 6 [2,3,5,11321] (by decide +kernel)
  · exact @power_one 339631 6 (339631-1) [false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 339631)^((339631-1)/2) ≠ 1 :=
      @power_ne_one 339631 6 ((339631-1)/2) [true,true,true,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 339631)^((339631-1)/3) ≠ 1 :=
      @power_ne_one 339631 6 ((339631-1)/3) [false,true,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 339631)^((339631-1)/5) ≠ 1 :=
      @power_ne_one 339631 6 ((339631-1)/5) [false,true,true,false,true,false,true,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11321 : (6 : ZMod 339631)^((339631-1)/11321) ≠ 1 :=
      @power_ne_one 339631 6 ((339631-1)/11321) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11321,h11321,True.intro⟩

theorem prime372299 : Nat.Prime 372299 := by
  apply prime_of_checked 372299 2 [2,186149] (by decide +kernel)
  · exact @power_one 372299 2 (372299-1) [false,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 372299)^((372299-1)/2) ≠ 1 :=
      @power_ne_one 372299 2 ((372299-1)/2) [true,false,true,false,false,true,false,false,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h186149 : (2 : ZMod 372299)^((372299-1)/186149) ≠ 1 :=
      @power_ne_one 372299 2 ((372299-1)/186149) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime186149,h186149,True.intro⟩

theorem prime399403 : Nat.Prime 399403 := by
  apply prime_of_checked 399403 3 [2,3,3,22189] (by decide +kernel)
  · exact @power_one 399403 3 (399403-1) [false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 399403)^((399403-1)/2) ≠ 1 :=
      @power_ne_one 399403 3 ((399403-1)/2) [true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 399403)^((399403-1)/3) ≠ 1 :=
      @power_ne_one 399403 3 ((399403-1)/3) [false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h22189 : (3 : ZMod 399403)^((399403-1)/22189) ≠ 1 :=
      @power_ne_one 399403 3 ((399403-1)/22189) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime22189,h22189,True.intro⟩

end A154258.ThreePrime621241
